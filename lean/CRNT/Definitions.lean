import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace CRNT

/-- A 3-species, m-reaction quadratic zero-one chemical reaction network. -/
structure ZeroOneQuadNetwork (m : ℕ) where
  reactant : Fin m → Fin 3 → ℕ
  product : Fin m → Fin 3 → ℕ
  reactant_zero_one : ∀ j i, reactant j i ≤ 1
  product_zero_one : ∀ j i, product j i ≤ 1
  quadratic : ∀ j, reactant j 0 + reactant j 1 + reactant j 2 ≤ 2
  has_quadratic : ∃ j, reactant j 0 + reactant j 1 + reactant j 2 = 2
  nontrivial : ∀ j, reactant j ≠ product j

/-- Stoichiometric matrix N ∈ ℝ^{3 × m}, with N_{i,j} = ν_{i,j} - μ_{i,j}. -/
def stoichMatrix {m : ℕ} (G : ZeroOneQuadNetwork m) : Matrix (Fin 3) (Fin m) ℝ :=
  fun i j => (G.product j i : ℝ) - (G.reactant j i : ℝ)

/-- Mass-action monomial x^{μ_j} for a reaction j. -/
def monomial {m : ℕ} (G : ZeroOneQuadNetwork m) (j : Fin m) (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ G.reactant j 0 * x 1 ^ G.reactant j 1 * x 2 ^ G.reactant j 2

/-- Mass-action ODE vector field f(κ, x) = N v(κ, x). -/
def massActionRHS {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  fun i => ∑ j : Fin m, stoichMatrix G i j * κ j * monomial G j x

/-- Partial derivative ∂(x^{μ_j})/∂x_k for a zero-one monomial. -/
def dMonomial {m : ℕ} (G : ZeroOneQuadNetwork m) (j : Fin m) (k : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  match k with
  | ⟨0, _⟩ => (G.reactant j 0 : ℝ) * x 0 ^ (G.reactant j 0 - 1) * x 1 ^ G.reactant j 1 * x 2 ^ G.reactant j 2
  | ⟨1, _⟩ => x 0 ^ G.reactant j 0 * ((G.reactant j 1 : ℝ) * x 1 ^ (G.reactant j 1 - 1)) * x 2 ^ G.reactant j 2
  | ⟨2, _⟩ => x 0 ^ G.reactant j 0 * x 1 ^ G.reactant j 1 * ((G.reactant j 2 : ℝ) * x 2 ^ (G.reactant j 2 - 1))

/-- Exact 3 × 3 Jacobian matrix Jac_f(κ, x) of the mass-action vector field. -/
def jacobian {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i k => ∑ j : Fin m, stoichMatrix G i j * κ j * dMonomial G j k x

/-- A strictly positive steady state of the mass-action system. -/
def IsPosSteadyState {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ) (x : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ (∀ i, massActionRHS G κ x i = 0)

/-- Nondegeneracy of a positive steady state (full-dimensional case: det Jac ≠ 0). -/
def IsNondegenerate {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ) (x : Fin 3 → ℝ) : Prop :=
  (jacobian G κ x).det ≠ 0

/-- Exponential stability of a steady state: every complex eigenvalue of Jac_f has Re(μ) < 0. -/
def IsExpStable {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ) (x : Fin 3 → ℝ) : Prop :=
  ∀ μ : ℂ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (jacobian G κ x).map Complex.ofReal).det = 0 →
    μ.re < 0

/-- Instability of a steady state: there exists a complex eigenvalue with Re(μ) > 0. -/
def IsUnstable {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ) (x : Fin 3 → ℝ) : Prop :=
  ∃ μ : ℂ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (jacobian G κ x).map Complex.ofReal).det = 0 ∧
    0 < μ.re

/-! ### Characteristic polynomial and 3 × 3 Routh–Hurwitz stability criterion -/

/-- Negative trace coefficient a₁ = -tr(J). -/
def rhA1 (J : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -(J 0 0 + J 1 1 + J 2 2)

/-- Sum of 2 × 2 principal minors a₂. -/
def rhA2 (J : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (J 0 0 * J 1 1 - J 0 1 * J 1 0) +
  (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
  (J 1 1 * J 2 2 - J 1 2 * J 2 1)

/-- Negative determinant coefficient a₃ = -det(J). -/
def rhA3 (J : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -J.det

/-- Explicit expansion of det(μ I - J) = μ³ + a₁ μ² + a₂ μ + a₃ for 3 × 3 real matrices. -/
lemma det_char_eq_cubic (J : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J.map Complex.ofReal).det =
      μ ^ 3 + (rhA1 J : ℂ) * μ ^ 2 + (rhA2 J : ℂ) * μ + (rhA3 J : ℂ) := by
  simp only [rhA1, rhA2, rhA3, Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, smul_eq_mul, Fin.isValue]
  norm_num
  ring

/-- 3 × 3 Routh–Hurwitz stability theorem: if a₁ > 0, a₃ > 0, and a₁ a₂ - a₃ > 0,
    then det(J) ≠ 0 and every complex eigenvalue of J has strictly negative real part. -/
theorem routh_hurwitz_stable (J : Matrix (Fin 3) (Fin 3) ℝ)
    (ha1 : 0 < rhA1 J) (ha3 : 0 < rhA3 J) (hRH : 0 < rhA1 J * rhA2 J - rhA3 J) :
    J.det ≠ 0 ∧
      ∀ μ : ℂ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J.map Complex.ofReal).det = 0 → μ.re < 0 := by
  have hdet : J.det ≠ 0 := by
    unfold rhA3 at ha3
    linarith
  refine ⟨hdet, ?_⟩
  intro μ hμ
  rw [det_char_eq_cubic] at hμ
  have hre : (μ ^ 3 + (rhA1 J : ℂ) * μ ^ 2 + (rhA2 J : ℂ) * μ + (rhA3 J : ℂ)).re = 0 := by
    rw [hμ]; simp
  have him : (μ ^ 3 + (rhA1 J : ℂ) * μ ^ 2 + (rhA2 J : ℂ) * μ + (rhA3 J : ℂ)).im = 0 := by
    rw [hμ]; simp
  set u : ℝ := μ.re
  set v : ℝ := μ.im
  set a1 : ℝ := rhA1 J
  set a2 : ℝ := rhA2 J
  set a3 : ℝ := rhA3 J
  have hre' : u ^ 3 - 3 * u * v ^ 2 + a1 * (u ^ 2 - v ^ 2) + a2 * u + a3 = 0 := by
    have : μ = ⟨u, v⟩ := by rfl
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      pow_succ, pow_zero, Complex.one_re, Complex.one_im, Complex.mul_im] at hre
    linarith
  have him' : v * (3 * u ^ 2 - v ^ 2 + 2 * a1 * u + a2) = 0 := by
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      pow_succ, pow_zero, Complex.one_re, Complex.one_im] at him
    linarith
  have ha2 : 0 < a2 := by nlinarith
  by_contra hu_neg
  push Not at hu_neg
  rcases mul_eq_zero.mp him' with hv | hv2
  · rw [hv] at hre'
    nlinarith [sq_nonneg u]
  · have hv2_eq : v ^ 2 = 3 * u ^ 2 + 2 * a1 * u + a2 := by linarith
    have hcomb : -8 * u ^ 3 - 8 * a1 * u ^ 2 - 2 * (a1 ^ 2 + a2) * u - (a1 * a2 - a3) = 0 := by
      nlinarith
    have hpos1 : 0 ≤ u ^ 3 := by positivity
    have hpos2 : 0 ≤ a1 * u ^ 2 := by positivity
    have hpos3 : 0 ≤ (a1 ^ 2 + a2) * u := by positivity
    nlinarith

/-- Instability criterion for 3 × 3 matrices: if det(J) > 0, then det(J) ≠ 0 and
    J admits a strictly positive real eigenvalue. -/
theorem unstable_of_det_pos (J : Matrix (Fin 3) (Fin 3) ℝ) (hdet : 0 < J.det) :
    J.det ≠ 0 ∧
      ∃ μ : ℂ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J.map Complex.ofReal).det = 0 ∧ 0 < μ.re := by
  refine ⟨ne_of_gt hdet, ?_⟩
  let a1 : ℝ := rhA1 J
  let a2 : ℝ := rhA2 J
  let a3 : ℝ := rhA3 J
  let p : ℝ → ℝ := fun r => r ^ 3 + a1 * r ^ 2 + a2 * r + a3
  have hp_cont : Continuous p := by fun_prop
  have hp0 : p 0 < 0 := by
    simp only [p, a3, rhA3]
    linarith
  let R : ℝ := |a1| + |a2| + |a3| + 1
  have hR_ge1 : 1 ≤ R := by
    dsimp [R]
    linarith [abs_nonneg a1, abs_nonneg a2, abs_nonneg a3]
  have hR_pos : 0 < R := by linarith
  have hpR : 0 < p R := by
    dsimp [p]
    have h1 : -|a1| * R ^ 2 ≤ a1 * R ^ 2 := by nlinarith [neg_abs_le a1, sq_nonneg R]
    have h2 : -|a2| * R ≤ a2 * R := by nlinarith [neg_abs_le a2]
    have h3 : -|a3| ≤ a3 := neg_abs_le a3
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hR2_1 : 1 ≤ R ^ 2 := by nlinarith
    have hbound : R ^ 3 = R * R ^ 2 := by ring
    nlinarith [abs_nonneg a1, abs_nonneg a2, abs_nonneg a3]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (p 0) (p R) := ⟨le_of_lt hp0, le_of_lt hpR⟩
  have hIVT := intermediate_value_Icc (le_of_lt hR_pos) hp_cont.continuousOn h0_mem
  rcases hIVT with ⟨r, ⟨hr0, _⟩, hpr⟩
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr0 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
  rw [det_char_eq_cubic]
  have hcast : ((p r : ℝ) : ℂ) = 0 := by rw [hpr]; simp
  simpa [p, a1, a2, a3] using hcast

/-! ### Proven-sound rational interval arithmetic for kernel-checked stability bounds -/

/-- Closed rational interval [lo, hi]. -/
structure QIv where
  lo : ℚ
  hi : ℚ

/-- Membership of a real number in a rational interval. -/
def QIv.mem (I : QIv) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def QIv.const (q : ℚ) : QIv := ⟨q, q⟩
def QIv.neg (I : QIv) : QIv := ⟨-I.hi, -I.lo⟩
def QIv.add (I J : QIv) : QIv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def QIv.sub (I J : QIv) : QIv := ⟨I.lo - J.hi, I.hi - J.lo⟩

def QIv.mul (I J : QIv) : QIv :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

def QIv.invPos (I : QIv) : QIv := ⟨I.hi⁻¹, I.lo⁻¹⟩

lemma QIv.mem_const (q : ℚ) : (QIv.const q).mem (q : ℝ) := ⟨le_rfl, le_rfl⟩

lemma QIv.mem_neg {I : QIv} {x : ℝ} (h : I.mem x) : (QIv.neg I).mem (-x) := by
  rcases h with ⟨h1, h2⟩
  simp only [QIv.mem, QIv.neg, Rat.cast_neg]
  exact ⟨by linarith, by linarith⟩

lemma QIv.mem_add {I J : QIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (QIv.add I J).mem (x + y) := by
  simp only [QIv.mem, QIv.add, Rat.cast_add]
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

lemma QIv.mem_sub {I J : QIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (QIv.sub I J).mem (x - y) := by
  simp only [QIv.mem, QIv.sub, Rat.cast_sub]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

lemma QIv.mem_mul {I J : QIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (QIv.mul I J).mem (x * y) := by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  have h1 : (0 : ℝ) ≤ (x - I.lo) * (y - J.lo) := mul_nonneg (by linarith) (by linarith)
  have h2 : (0 : ℝ) ≤ (I.hi - x) * (J.hi - y) := mul_nonneg (by linarith) (by linarith)
  have h3 : (0 : ℝ) ≤ (x - I.lo) * (J.hi - y) := mul_nonneg (by linarith) (by linarith)
  have h4 : (0 : ℝ) ≤ (I.hi - x) * (y - J.lo) := mul_nonneg (by linarith) (by linarith)
  constructor
  · simp only [QIv.mul, Rat.cast_min, Rat.cast_mul]
    by_cases hy0 : (0 : ℝ) ≤ y
    · by_cases hx0 : (0 : ℝ) ≤ I.lo
      · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by nlinarith))
      · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by nlinarith))
    · by_cases hx0 : (0 : ℝ) ≤ I.hi
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by nlinarith))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by nlinarith))
  · simp only [QIv.mul, Rat.cast_max, Rat.cast_mul]
    by_cases hy0 : (0 : ℝ) ≤ y
    · by_cases hx0 : (0 : ℝ) ≤ I.hi
      · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    · by_cases hx0 : (0 : ℝ) ≤ I.lo
      · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_left _ _))
      · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_left _ _))

lemma QIv.mem_divPos {I J : QIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) (hJ : 0 < J.lo) :
    (QIv.mul I (QIv.invPos J)).mem (x / y) := by
  rw [div_eq_mul_inv]
  apply QIv.mem_mul hx
  have hJlo : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast hJ
  have hy_pos : 0 < y := lt_of_lt_of_le hJlo hy.1
  have hJhi : (0 : ℝ) < (J.hi : ℝ) := lt_of_lt_of_le hy_pos hy.2
  refine ⟨?_, ?_⟩
  · simp only [QIv.invPos, Rat.cast_inv]
    exact (inv_le_inv₀ hJhi hy_pos).mpr hy.2
  · simp only [QIv.invPos, Rat.cast_inv]
    exact (inv_le_inv₀ hy_pos hJlo).mpr hy.1

lemma QIv.pos_of_lo_pos {I : QIv} {x : ℝ} (h : I.mem x) (hlo : 0 < I.lo) : 0 < x :=
  lt_of_lt_of_le (by exact_mod_cast hlo) h.1

/-- If a 3 × m real matrix has a right inverse B (A * B = 1), its rank is 3. -/
theorem rank_eq_three_of_right_inv {m : ℕ} (A : Matrix (Fin 3) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin 3) ℝ) (hAB : A * B = 1) : A.rank = 3 := by
  have hsurj : Function.Surjective A.mulVecLin := by
    intro v
    refine ⟨B.mulVec v, ?_⟩
    change A.mulVec (B.mulVec v) = v
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]

end CRNT
