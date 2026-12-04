import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pi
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

/-- Exact 3 × 3 Jacobian matrix Jac_f(κ, x) of the mass-action vector field (explicit formula). -/
def jacobian {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i k => ∑ j : Fin m, stoichMatrix G i j * κ j * dMonomial G j k x

/-- Coordinate projection `(Fin 3 → ℝ) →L[ℝ] ℝ`. -/
abbrev coordProj (k : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k

/-- Exact 3 × 3 Jacobian as a continuous linear map `(Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)`. -/
def jacobianCLM {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ) (x : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ k : Fin 3, jacobian G κ x i k • coordProj k

/-- Exact 3 × 3 matrix of Mathlib's Fréchet derivative `fderiv ℝ (massActionRHS G κ) x`
    in the standard basis of `Fin 3 → ℝ`. -/
noncomputable def fderivMatrix {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (massActionRHS G κ) x).toLinearMap

/-- Fréchet derivative of a single mass-action monomial `x ↦ x^{μ_j}` on `Fin 3 → ℝ`. -/
lemma hasFDerivAt_monomial {m : ℕ} (G : ZeroOneQuadNetwork m) (j : Fin m) (x : Fin 3 → ℝ) :
    HasFDerivAt (monomial G j)
      (∑ k : Fin 3, dMonomial G j k x • coordProj k) x := by
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0 ^ G.reactant j 0)
      (((G.reactant j 0 : ℕ) • x 0 ^ (G.reactant j 0 - 1)) • coordProj 0) x :=
    (hasFDerivAt_apply (0 : Fin 3) x).pow (G.reactant j 0)
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => y 1 ^ G.reactant j 1)
      (((G.reactant j 1 : ℕ) • x 1 ^ (G.reactant j 1 - 1)) • coordProj 1) x :=
    (hasFDerivAt_apply (1 : Fin 3) x).pow (G.reactant j 1)
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ => y 2 ^ G.reactant j 2)
      (((G.reactant j 2 : ℕ) • x 2 ^ (G.reactant j 2 - 1)) • coordProj 2) x :=
    (hasFDerivAt_apply (2 : Fin 3) x).pow (G.reactant j 2)
  have h012 := (h0.mul h1).mul h2
  have hfun : monomial G j =
      ((fun y : Fin 3 → ℝ => y 0 ^ G.reactant j 0) * fun y => y 1 ^ G.reactant j 1) *
        fun y => y 2 ^ G.reactant j 2 := rfl
  have hderiv :
      (∑ k : Fin 3, dMonomial G j k x • coordProj k) =
      ((fun y : Fin 3 → ℝ => y 0 ^ G.reactant j 0) * fun y : Fin 3 → ℝ => y 1 ^ G.reactant j 1) x •
          ((G.reactant j 2 : ℕ) • x 2 ^ (G.reactant j 2 - 1)) • coordProj 2 +
        x 2 ^ G.reactant j 2 •
          (x 0 ^ G.reactant j 0 • ((G.reactant j 1 : ℕ) • x 1 ^ (G.reactant j 1 - 1)) • coordProj 1 +
            x 1 ^ G.reactant j 1 • ((G.reactant j 0 : ℕ) • x 0 ^ (G.reactant j 0 - 1)) • coordProj 0) := by
    ext v
    simp [coordProj, Fin.sum_univ_three, dMonomial]
    ring
  rw [hfun, hderiv]
  exact h012

/-- The mass-action vector field `massActionRHS G κ` has Fréchet derivative equal to
    `jacobianCLM G κ x` at every `x : Fin 3 → ℝ`. -/
theorem hasFDerivAt_massActionRHS {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ)
    (x : Fin 3 → ℝ) :
    HasFDerivAt (massActionRHS G κ) (jacobianCLM G κ x) x := by
  have hcoord : ∀ i : Fin 3,
      HasFDerivAt (fun y : Fin 3 → ℝ => massActionRHS G κ y i)
        (∑ k : Fin 3, jacobian G κ x i k • coordProj k) x := by
    intro i
    have hsum : HasFDerivAt
        (fun y : Fin 3 → ℝ => ∑ j : Fin m, (stoichMatrix G i j * κ j) * monomial G j y)
        (∑ j : Fin m, (stoichMatrix G i j * κ j) •
          (∑ k : Fin 3, dMonomial G j k x • coordProj k)) x :=
      HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_monomial G j x).const_mul (stoichMatrix G i j * κ j)
    have hfun : (fun y : Fin 3 → ℝ => massActionRHS G κ y i) =
        fun y : Fin 3 → ℝ => ∑ j : Fin m, (stoichMatrix G i j * κ j) * monomial G j y := rfl
    have hderiv :
        (∑ k : Fin 3, jacobian G κ x i k • coordProj k) =
        ∑ j : Fin m, (stoichMatrix G i j * κ j) •
          (∑ k : Fin 3, dMonomial G j k x • coordProj k) := by
      ext v
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        coordProj, ContinuousLinearMap.proj_apply, smul_eq_mul, jacobian,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    rw [hfun, hderiv]
    exact hsum
  exact hasFDerivAt_pi.mpr hcoord

/-- Mathlib's `fderiv ℝ (massActionRHS G κ) x` equals `jacobianCLM G κ x`. -/
theorem fderiv_massActionRHS {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ)
    (x : Fin 3 → ℝ) :
    fderiv ℝ (massActionRHS G κ) x = jacobianCLM G κ x :=
  (hasFDerivAt_massActionRHS G κ x).fderiv

/-- Evaluating Mathlib's Fréchet derivative on a tangent vector `v` gives `(jacobian G κ x).mulVec v`. -/
theorem fderiv_massActionRHS_apply {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ)
    (x v : Fin 3 → ℝ) :
    fderiv ℝ (massActionRHS G κ) x v = (jacobian G κ x).mulVec v := by
  rw [fderiv_massActionRHS]
  ext i
  simp [jacobianCLM, coordProj, Matrix.mulVec, dotProduct]

/-- The matrix of Mathlib's Fréchet derivative `fderiv ℝ (massActionRHS G κ) x` coincides
    identically with the explicit Jacobian matrix `jacobian G κ x`. -/
theorem fderivMatrix_eq_jacobian {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ)
    (x : Fin 3 → ℝ) :
    fderivMatrix G κ x = jacobian G κ x := by
  rw [fderivMatrix]
  ext i k
  change fderiv ℝ (massActionRHS G κ) x (Pi.single k 1) i = jacobian G κ x i k
  rw [fderiv_massActionRHS_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- A strictly positive steady state of the mass-action system. -/
def IsPosSteadyState {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ) (x : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ (∀ i, massActionRHS G κ x i = 0)

/-- Nondegeneracy of a positive steady state: `det(fderiv ℝ (massActionRHS G κ) x) ≠ 0`. -/
def IsNondegenerate {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ) (x : Fin 3 → ℝ) : Prop :=
  (fderivMatrix G κ x).det ≠ 0

/-- Exponential stability of a steady state: every complex eigenvalue of the Mathlib Fréchet
    derivative `fderiv ℝ (massActionRHS G κ) x` has `Re(μ) < 0`. -/
def IsExpStable {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ) (x : Fin 3 → ℝ) : Prop :=
  ∀ μ : ℂ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (fderivMatrix G κ x).map Complex.ofReal).det = 0 →
    μ.re < 0

/-- Instability of a steady state: the Mathlib Fréchet derivative `fderiv ℝ (massActionRHS G κ) x`
    admits a complex eigenvalue with `Re(μ) > 0`. -/
def IsUnstable {m : ℕ} (G : ZeroOneQuadNetwork m) (κ : Fin m → ℝ) (x : Fin 3 → ℝ) : Prop :=
  ∃ μ : ℂ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (fderivMatrix G κ x).map Complex.ofReal).det = 0 ∧
    0 < μ.re

lemma isNondegenerate_and_expStable_of_jacobian {m : ℕ} {G : ZeroOneQuadNetwork m}
    {κ : Fin m → ℝ} {x : Fin 3 → ℝ}
    (h : (jacobian G κ x).det ≠ 0 ∧
      ∀ μ : ℂ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (jacobian G κ x).map Complex.ofReal).det = 0 →
        μ.re < 0) :
    IsNondegenerate G κ x ∧ IsExpStable G κ x := by
  simpa [IsNondegenerate, IsExpStable, fderivMatrix_eq_jacobian] using h

lemma isNondegenerate_and_unstable_of_jacobian {m : ℕ} {G : ZeroOneQuadNetwork m}
    {κ : Fin m → ℝ} {x : Fin 3 → ℝ}
    (h : (jacobian G κ x).det ≠ 0 ∧
      ∃ μ : ℂ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (jacobian G κ x).map Complex.ofReal).det = 0 ∧
        0 < μ.re) :
    IsNondegenerate G κ x ∧ IsUnstable G κ x := by
  simpa [IsNondegenerate, IsUnstable, fderivMatrix_eq_jacobian] using h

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

/-! ### Elementary polynomial root-exhaustion lemmas (cubic / quartic / quintic) -/

/-- A degree-≤3 polynomial over ℝ vanishing at 4 pairwise-distinct points is identically zero. -/
lemma cubic_four_roots_zero {d3 d2 d1 d0 r1 r2 r3 r4 : ℝ}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4)
    (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h34 : r3 ≠ r4)
    (hr1 : d3 * r1 ^ 3 + d2 * r1 ^ 2 + d1 * r1 + d0 = 0)
    (hr2 : d3 * r2 ^ 3 + d2 * r2 ^ 2 + d1 * r2 + d0 = 0)
    (hr3 : d3 * r3 ^ 3 + d2 * r3 ^ 2 + d1 * r3 + d0 = 0)
    (hr4 : d3 * r4 ^ 3 + d2 * r4 ^ 2 + d1 * r4 + d0 = 0) :
    d3 = 0 ∧ d2 = 0 ∧ d1 = 0 ∧ d0 = 0 := by
  have hsub2 : d3 * (r2 ^ 2 + r2 * r1 + r1 ^ 2) + d2 * (r2 + r1) + d1 = 0 := by
    have h : (r2 - r1) * (d3 * (r2 ^ 2 + r2 * r1 + r1 ^ 2) + d2 * (r2 + r1) + d1) = 0 := by
      linear_combination hr2 - hr1
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm h12))
  have hsub3 : d3 * (r3 ^ 2 + r3 * r1 + r1 ^ 2) + d2 * (r3 + r1) + d1 = 0 := by
    have h : (r3 - r1) * (d3 * (r3 ^ 2 + r3 * r1 + r1 ^ 2) + d2 * (r3 + r1) + d1) = 0 := by
      linear_combination hr3 - hr1
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm h13))
  have hsub4 : d3 * (r4 ^ 2 + r4 * r1 + r1 ^ 2) + d2 * (r4 + r1) + d1 = 0 := by
    have h : (r4 - r1) * (d3 * (r4 ^ 2 + r4 * r1 + r1 ^ 2) + d2 * (r4 + r1) + d1) = 0 := by
      linear_combination hr4 - hr1
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm h14))
  have hsub32 : d3 * (r3 + r2 + r1) + d2 = 0 := by
    have h : (r3 - r2) * (d3 * (r3 + r2 + r1) + d2) = 0 := by
      linear_combination hsub3 - hsub2
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm h23))
  have hsub42 : d3 * (r4 + r2 + r1) + d2 = 0 := by
    have h : (r4 - r2) * (d3 * (r4 + r2 + r1) + d2) = 0 := by
      linear_combination hsub4 - hsub2
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm h24))
  have hd3 : d3 = 0 := by
    have h : (r4 - r3) * d3 = 0 := by linear_combination hsub42 - hsub32
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm h34))
  have hd2 : d2 = 0 := by rw [hd3] at hsub32; linarith
  have hd1 : d1 = 0 := by rw [hd3, hd2] at hsub2; linarith
  have hd0 : d0 = 0 := by rw [hd3, hd2, hd1] at hr1; linarith
  exact ⟨hd3, hd2, hd1, hd0⟩

/-- A degree-≤4 polynomial over ℝ vanishing at 5 pairwise-distinct points is identically zero. -/
lemma quartic_five_roots_zero {d4 d3 d2 d1 d0 r1 r2 r3 r4 r5 : ℝ}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4) (h15 : r1 ≠ r5)
    (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h25 : r2 ≠ r5)
    (h34 : r3 ≠ r4) (h35 : r3 ≠ r5) (h45 : r4 ≠ r5)
    (hr1 : d4 * r1 ^ 4 + d3 * r1 ^ 3 + d2 * r1 ^ 2 + d1 * r1 + d0 = 0)
    (hr2 : d4 * r2 ^ 4 + d3 * r2 ^ 3 + d2 * r2 ^ 2 + d1 * r2 + d0 = 0)
    (hr3 : d4 * r3 ^ 4 + d3 * r3 ^ 3 + d2 * r3 ^ 2 + d1 * r3 + d0 = 0)
    (hr4 : d4 * r4 ^ 4 + d3 * r4 ^ 3 + d2 * r4 ^ 2 + d1 * r4 + d0 = 0)
    (hr5 : d4 * r5 ^ 4 + d3 * r5 ^ 3 + d2 * r5 ^ 2 + d1 * r5 + d0 = 0) :
    d4 = 0 ∧ d3 = 0 ∧ d2 = 0 ∧ d1 = 0 ∧ d0 = 0 := by
  have hred : ∀ r : ℝ, r ≠ r5 →
      d4 * r ^ 4 + d3 * r ^ 3 + d2 * r ^ 2 + d1 * r + d0 = 0 →
      d4 * r ^ 3 + (d4 * r5 + d3) * r ^ 2 + (d4 * r5 ^ 2 + d3 * r5 + d2) * r +
        (d4 * r5 ^ 3 + d3 * r5 ^ 2 + d2 * r5 + d1) = 0 := by
    intro r hne hr
    have hfac : (r - r5) *
        (d4 * r ^ 3 + (d4 * r5 + d3) * r ^ 2 + (d4 * r5 ^ 2 + d3 * r5 + d2) * r +
          (d4 * r5 ^ 3 + d3 * r5 ^ 2 + d2 * r5 + d1)) = 0 := by
      linear_combination hr - hr5
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have ⟨hd4, hc2, hc1, hc0⟩ := cubic_four_roots_zero h12 h13 h14 h23 h24 h34
    (hred r1 h15 hr1) (hred r2 h25 hr2) (hred r3 h35 hr3) (hred r4 h45 hr4)
  have hd3 : d3 = 0 := by rw [hd4] at hc2; linarith
  have hd2 : d2 = 0 := by rw [hd4, hd3] at hc1; linarith
  have hd1 : d1 = 0 := by rw [hd4, hd3, hd2] at hc0; linarith
  have hd0 : d0 = 0 := by rw [hd4, hd3, hd2, hd1] at hr5; linarith
  exact ⟨hd4, hd3, hd2, hd1, hd0⟩

/-- A quartic with nonzero leading coefficient and 4 distinct roots has no other real roots. -/
lemma quartic_four_roots_exhaust {a4 a3 a2 a1 a0 r1 r2 r3 r4 y : ℝ}
    (ha4 : a4 ≠ 0)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4)
    (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h34 : r3 ≠ r4)
    (hr1 : a4 * r1 ^ 4 + a3 * r1 ^ 3 + a2 * r1 ^ 2 + a1 * r1 + a0 = 0)
    (hr2 : a4 * r2 ^ 4 + a3 * r2 ^ 3 + a2 * r2 ^ 2 + a1 * r2 + a0 = 0)
    (hr3 : a4 * r3 ^ 4 + a3 * r3 ^ 3 + a2 * r3 ^ 2 + a1 * r3 + a0 = 0)
    (hr4 : a4 * r4 ^ 4 + a3 * r4 ^ 3 + a2 * r4 ^ 2 + a1 * r4 + a0 = 0)
    (hy : a4 * y ^ 4 + a3 * y ^ 3 + a2 * y ^ 2 + a1 * y + a0 = 0) :
    y = r1 ∨ y = r2 ∨ y = r3 ∨ y = r4 := by
  let d3 := a3 + a4 * (r1 + r2 + r3 + r4)
  let d2 := a2 - a4 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4)
  let d1 := a1 + a4 * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4)
  let d0 := a0 - a4 * (r1 * r2 * r3 * r4)
  have hdiff : ∀ z : ℝ,
      a4 * z ^ 4 + a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0 -
        a4 * (z - r1) * (z - r2) * (z - r3) * (z - r4) =
      d3 * z ^ 3 + d2 * z ^ 2 + d1 * z + d0 := by
    intro z; dsimp only [d3, d2, d1, d0]; ring
  have hq : ∀ z : ℝ, a4 * z ^ 4 + a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0 = 0 →
      (z - r1) * (z - r2) * (z - r3) * (z - r4) = 0 →
      d3 * z ^ 3 + d2 * z ^ 2 + d1 * z + d0 = 0 := by
    intro z h1 h2; rw [← hdiff z, h1]; linear_combination -a4 * h2
  have ⟨hd3, hd2, hd1, hd0⟩ := cubic_four_roots_zero h12 h13 h14 h23 h24 h34
    (hq r1 hr1 (by ring)) (hq r2 hr2 (by ring)) (hq r3 hr3 (by ring)) (hq r4 hr4 (by ring))
  have hfac : a4 * (y - r1) * (y - r2) * (y - r3) * (y - r4) = 0 := by
    have h := hdiff y
    rw [hy, hd3, hd2, hd1, hd0] at h
    linarith
  have hprod : (y - r1) * (y - r2) * (y - r3) * (y - r4) = 0 := by
    have h : a4 * ((y - r1) * (y - r2) * (y - r3) * (y - r4)) = 0 := by linear_combination hfac
    exact (mul_eq_zero.mp h).resolve_left ha4
  rcases mul_eq_zero.mp hprod with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12' | h3
    · rcases mul_eq_zero.mp h12' with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
  · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h4)))

/-- A quintic with nonzero leading coefficient and 5 distinct roots has no other real roots. -/
lemma quintic_five_roots_exhaust {a5 a4 a3 a2 a1 a0 r1 r2 r3 r4 r5 y : ℝ}
    (ha5 : a5 ≠ 0)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4) (h15 : r1 ≠ r5)
    (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h25 : r2 ≠ r5)
    (h34 : r3 ≠ r4) (h35 : r3 ≠ r5) (h45 : r4 ≠ r5)
    (hr1 : a5 * r1 ^ 5 + a4 * r1 ^ 4 + a3 * r1 ^ 3 + a2 * r1 ^ 2 + a1 * r1 + a0 = 0)
    (hr2 : a5 * r2 ^ 5 + a4 * r2 ^ 4 + a3 * r2 ^ 3 + a2 * r2 ^ 2 + a1 * r2 + a0 = 0)
    (hr3 : a5 * r3 ^ 5 + a4 * r3 ^ 4 + a3 * r3 ^ 3 + a2 * r3 ^ 2 + a1 * r3 + a0 = 0)
    (hr4 : a5 * r4 ^ 5 + a4 * r4 ^ 4 + a3 * r4 ^ 3 + a2 * r4 ^ 2 + a1 * r4 + a0 = 0)
    (hr5 : a5 * r5 ^ 5 + a4 * r5 ^ 4 + a3 * r5 ^ 3 + a2 * r5 ^ 2 + a1 * r5 + a0 = 0)
    (hy : a5 * y ^ 5 + a4 * y ^ 4 + a3 * y ^ 3 + a2 * y ^ 2 + a1 * y + a0 = 0) :
    y = r1 ∨ y = r2 ∨ y = r3 ∨ y = r4 ∨ y = r5 := by
  let e1 := r1 + r2 + r3 + r4 + r5
  let e2 := r1 * r2 + r1 * r3 + r1 * r4 + r1 * r5 + r2 * r3 + r2 * r4 + r2 * r5 +
    r3 * r4 + r3 * r5 + r4 * r5
  let e3 := r1 * r2 * r3 + r1 * r2 * r4 + r1 * r2 * r5 + r1 * r3 * r4 + r1 * r3 * r5 +
    r1 * r4 * r5 + r2 * r3 * r4 + r2 * r3 * r5 + r2 * r4 * r5 + r3 * r4 * r5
  let e4 := r1 * r2 * r3 * r4 + r1 * r2 * r3 * r5 + r1 * r2 * r4 * r5 +
    r1 * r3 * r4 * r5 + r2 * r3 * r4 * r5
  let e5 := r1 * r2 * r3 * r4 * r5
  let d4 := a4 + a5 * e1
  let d3 := a3 - a5 * e2
  let d2 := a2 + a5 * e3
  let d1 := a1 - a5 * e4
  let d0 := a0 + a5 * e5
  have hdiff : ∀ z : ℝ,
      a5 * z ^ 5 + a4 * z ^ 4 + a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0 -
        a5 * (z - r1) * (z - r2) * (z - r3) * (z - r4) * (z - r5) =
      d4 * z ^ 4 + d3 * z ^ 3 + d2 * z ^ 2 + d1 * z + d0 := by
    intro z; dsimp only [d4, d3, d2, d1, d0, e1, e2, e3, e4, e5]; ring
  have hq : ∀ z : ℝ, a5 * z ^ 5 + a4 * z ^ 4 + a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0 = 0 →
      (z - r1) * (z - r2) * (z - r3) * (z - r4) * (z - r5) = 0 →
      d4 * z ^ 4 + d3 * z ^ 3 + d2 * z ^ 2 + d1 * z + d0 = 0 := by
    intro z h1 h2; rw [← hdiff z, h1]; linear_combination -a5 * h2
  have ⟨hd4, hd3, hd2, hd1, hd0⟩ := quartic_five_roots_zero h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    (hq r1 hr1 (by ring)) (hq r2 hr2 (by ring)) (hq r3 hr3 (by ring))
    (hq r4 hr4 (by ring)) (hq r5 hr5 (by ring))
  have hfac : a5 * (y - r1) * (y - r2) * (y - r3) * (y - r4) * (y - r5) = 0 := by
    have h := hdiff y
    rw [hy, hd4, hd3, hd2, hd1, hd0] at h
    linarith
  have hprod : (y - r1) * (y - r2) * (y - r3) * (y - r4) * (y - r5) = 0 := by
    have h : a5 * ((y - r1) * (y - r2) * (y - r3) * (y - r4) * (y - r5)) = 0 := by
      linear_combination hfac
    exact (mul_eq_zero.mp h).resolve_left ha5
  rcases mul_eq_zero.mp hprod with h1234 | h5
  · rcases mul_eq_zero.mp h1234 with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12' | h3
      · rcases mul_eq_zero.mp h12' with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h5))))

end CRNT
