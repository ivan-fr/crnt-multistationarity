import CRNT.Definitions

namespace CRNT.Tristable383

/-- The 8 reactant complexes of our minimal (3, 8, 3) tristable quadratic zero-one network:
    0: 0, 1: X1, 2: X2, 3: X3, 4: X1+X2, 5: X1+X2, 6: X1+X3, 7: X2+X3. -/
def reactant383 : Fin 8 → Fin 3 → ℕ
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 0, 1]
  | 4 => ![1, 1, 0]
  | 5 => ![1, 1, 0]
  | 6 => ![1, 0, 1]
  | 7 => ![0, 1, 1]

/-- The 8 product complexes of our (3, 8, 3) network:
    0: X1, 1: X1+X2+X3, 2: 0, 3: X2, 4: X3, 5: X2+X3, 6: X1, 7: X1+X2+X3. -/
def product383 : Fin 8 → Fin 3 → ℕ
  | 0 => ![1, 0, 0]
  | 1 => ![1, 1, 1]
  | 2 => ![0, 0, 0]
  | 3 => ![0, 1, 0]
  | 4 => ![0, 0, 1]
  | 5 => ![0, 1, 1]
  | 6 => ![1, 0, 0]
  | 7 => ![1, 1, 1]

/-- The (3, 8, 3) quadratic zero-one reaction network. -/
def net383 : ZeroOneQuadNetwork 8 where
  reactant := reactant383
  product := product383
  reactant_zero_one := by
    intro j i
    fin_cases j <;> fin_cases i <;> decide
  product_zero_one := by
    intro j i
    fin_cases j <;> fin_cases i <;> decide
  quadratic := by
    intro j
    fin_cases j <;> decide
  has_quadratic := ⟨4, by decide⟩
  nontrivial := by
    intro j h
    fin_cases j
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 2) (by decide)
    · exact absurd (congrFun h 0) (by decide)

/-- Small exact positive integer rate constants κ = (6, 1, 7, 150, 219, 116, 225, 21). -/
def rates383 : Fin 8 → ℝ
  | 0 => 6
  | 1 => 1
  | 2 => 7
  | 3 => 150
  | 4 => 219
  | 5 => 116
  | 6 => 225
  | 7 => 21

lemma rates383_pos : ∀ j : Fin 8, 0 < rates383 j := by
  intro j
  fin_cases j <;> norm_num [rates383]

/-- The stoichiometric matrix of net383 has full rank 3 (3-dimensional stoichiometric subspace). -/
theorem stoichMatrix_net383_rank : (stoichMatrix net383).rank = 3 := by
  let B : Matrix (Fin 8) (Fin 3) ℝ := fun j k =>
    match j, k with
    | 0, 0 => 1
    | 2, 1 => -1
    | 6, 2 => -1
    | _, _ => 0
  apply rank_eq_three_of_right_inv _ B
  ext i k
  fin_cases i <;> fin_cases k <;>
    (rw [Matrix.mul_apply, Matrix.one_apply];
     simp [Fin.sum_univ_eight, stoichMatrix, net383, reactant383, product383, B])

/-! ### Explicit ODE vector field and Jacobian formulas -/

lemma rhs383_0 (x : Fin 3 → ℝ) :
    massActionRHS net383 rates383 x 0 = 6 - 335 * x 0 * x 1 + 21 * x 1 * x 2 := by
  simp [massActionRHS, Fin.sum_univ_eight, stoichMatrix, monomial, net383, reactant383, product383,
    rates383]
  ring

lemma rhs383_1 (x : Fin 3 → ℝ) :
    massActionRHS net383 rates383 x 1 = x 0 - 7 * x 1 + 150 * x 2 - 219 * x 0 * x 1 := by
  simp [massActionRHS, Fin.sum_univ_eight, stoichMatrix, monomial, net383, reactant383, product383,
    rates383]
  ring

lemma rhs383_2 (x : Fin 3 → ℝ) :
    massActionRHS net383 rates383 x 2 = x 0 - 150 * x 2 + 335 * x 0 * x 1 - 225 * x 0 * x 2 := by
  simp [massActionRHS, Fin.sum_univ_eight, stoichMatrix, monomial, net383, reactant383, product383,
    rates383]
  ring

lemma jac383_entries (x : Fin 3 → ℝ) :
    jacobian net383 rates383 x 0 0 = -335 * x 1 ∧
    jacobian net383 rates383 x 0 1 = 21 * x 2 - 335 * x 0 ∧
    jacobian net383 rates383 x 0 2 = 21 * x 1 ∧
    jacobian net383 rates383 x 1 0 = 1 - 219 * x 1 ∧
    jacobian net383 rates383 x 1 1 = -(7 + 219 * x 0) ∧
    jacobian net383 rates383 x 1 2 = 150 ∧
    jacobian net383 rates383 x 2 0 = 1 + 335 * x 1 - 225 * x 2 ∧
    jacobian net383 rates383 x 2 1 = 335 * x 0 ∧
    jacobian net383 rates383 x 2 2 = -(150 + 225 * x 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [jacobian, Fin.sum_univ_eight, stoichMatrix, dMonomial, net383, reactant383, product383,
      rates383]; try ring)

/-! ### Radical-free exact rational reduction to a degree-5 univariate polynomial -/

def den383 (y : ℝ) : ℝ := y * (50271 - 4599 * y)
noncomputable def x1_383 (y : ℝ) : ℝ := (900 + 147 * y ^ 2) / den383 y
noncomputable def x3_383 (y : ℝ) : ℝ := (2345 * y ^ 2 + 1314 * y - 6) / den383 y
noncomputable def state383 (y : ℝ) : Fin 3 → ℝ
  | 0 => x1_383 y
  | 1 => y
  | 2 => x3_383 y

def P383 (y : ℝ) : ℝ :=
  25164195 * y ^ 5 - 446117413 * y ^ 4 + 2022114507 * y ^ 3 -
  529483350 * y ^ 2 + 19510800 * y - 135000

lemma steady_of_P383_zero {y : ℝ} (hy : 0 < y) (hlin : 0 < 50271 - 4599 * y)
    (hx3num : 0 < 2345 * y ^ 2 + 1314 * y - 6) (hP : P383 y = 0) :
    IsPosSteadyState net383 rates383 (state383 y) := by
  have hden : 0 < den383 y := mul_pos hy hlin
  have hx1_pos : 0 < x1_383 y := div_pos (by nlinarith [sq_nonneg y]) hden
  have hx3_pos : 0 < x3_383 y := div_pos hx3num hden
  have hy_ne : y ≠ 0 := ne_of_gt hy
  have hlin_ne : 50271 - 4599 * y ≠ 0 := ne_of_gt hlin
  have hden_ne : den383 y ≠ 0 := ne_of_gt hden
  have h1 : x1_383 y * den383 y = 900 + 147 * y ^ 2 := div_mul_cancel₀ _ hden_ne
  have h3 : x3_383 y * den383 y = 2345 * y ^ 2 + 1314 * y - 6 := div_mul_cancel₀ _ hden_ne
  constructor
  · intro i
    fin_cases i
    · simpa [state383] using hx1_pos
    · simpa [state383] using hy
    · simpa [state383] using hx3_pos
  · intro i
    fin_cases i
    · change massActionRHS net383 rates383 (state383 y) 0 = 0
      rw [rhs383_0]
      change 6 - 335 * x1_383 y * y + 21 * y * x3_383 y = 0
      apply mul_right_cancel₀ hden_ne
      simp only [zero_mul]
      have hd : den383 y = y * (50271 - 4599 * y) := rfl
      linear_combination -335 * y * h1 + 21 * y * h3 + 6 * hd
    · change massActionRHS net383 rates383 (state383 y) 1 = 0
      rw [rhs383_1]
      change x1_383 y - 7 * y + 150 * x3_383 y - 219 * x1_383 y * y = 0
      apply mul_right_cancel₀ hden_ne
      simp only [zero_mul]
      have hd : den383 y = y * (50271 - 4599 * y) := rfl
      linear_combination (1 - 219 * y) * h1 + 150 * h3 - 7 * y * hd
    · change massActionRHS net383 rates383 (state383 y) 2 = 0
      rw [rhs383_2]
      change x1_383 y - 150 * x3_383 y + 335 * x1_383 y * y - 225 * x1_383 y * x3_383 y = 0
      apply mul_right_cancel₀ (pow_ne_zero 2 hden_ne)
      simp only [zero_mul]
      have hd : den383 y = y * (50271 - 4599 * y) := rfl
      have h13 : (x1_383 y * den383 y) * (x3_383 y * den383 y) =
          (900 + 147 * y ^ 2) * (2345 * y ^ 2 + 1314 * y - 6) := by rw [h1, h3]
      unfold P383 at hP
      linear_combination (1 + 335 * y) * den383 y * h1 - 150 * den383 y * h3 - 225 * h13 +
        ((900 + 147 * y ^ 2) * (1 + 335 * y) - 150 * (2345 * y ^ 2 + 1314 * y - 6)) * hd - 9 * hP

/-! ### Division-free rational interval bounds for Jacobian & Routh–Hurwitz certification -/

structure JacIvBox383 where
  a1 : QIv
  a2 : QIv
  det : QIv
  a3 : QIv
  rh : QIv

def mkJacBox383 (x1 y x3 : QIv) : JacIvBox383 :=
  let j00 : QIv := QIv.mul (QIv.const (-335)) y
  let j01 : QIv := QIv.sub (QIv.mul (QIv.const 21) x3) (QIv.mul (QIv.const 335) x1)
  let j02 : QIv := QIv.mul (QIv.const 21) y
  let j10 : QIv := QIv.sub (QIv.const 1) (QIv.mul (QIv.const 219) y)
  let j11 : QIv := QIv.neg (QIv.add (QIv.const 7) (QIv.mul (QIv.const 219) x1))
  let j12 : QIv := QIv.const 150
  let j20 : QIv := QIv.sub (QIv.add (QIv.const 1) (QIv.mul (QIv.const 335) y)) (QIv.mul (QIv.const 225) x3)
  let j21 : QIv := QIv.mul (QIv.const 335) x1
  let j22 : QIv := QIv.neg (QIv.add (QIv.const 150) (QIv.mul (QIv.const 225) x1))
  let a1 : QIv := QIv.neg (QIv.add (QIv.add j00 j11) j22)
  let m01 : QIv := QIv.sub (QIv.mul j00 j11) (QIv.mul j01 j10)
  let m02 : QIv := QIv.sub (QIv.mul j00 j22) (QIv.mul j02 j20)
  let m12 : QIv := QIv.sub (QIv.mul j11 j22) (QIv.mul j12 j21)
  let a2 : QIv := QIv.add (QIv.add m01 m02) m12
  let det : QIv :=
    QIv.add
      (QIv.sub
        (QIv.mul j00 (QIv.sub (QIv.mul j11 j22) (QIv.mul j12 j21)))
        (QIv.mul j01 (QIv.sub (QIv.mul j10 j22) (QIv.mul j12 j20))))
      (QIv.mul j02 (QIv.sub (QIv.mul j10 j21) (QIv.mul j11 j20)))
  let a3 : QIv := QIv.neg det
  let rh : QIv := QIv.sub (QIv.mul a1 a2) a3
  ⟨a1, a2, det, a3, rh⟩

lemma jacBox383_sound {Ix1 Iy Ix3 : QIv} {y : ℝ}
    (hx1 : Ix1.mem (x1_383 y)) (hy : Iy.mem y) (hx3 : Ix3.mem (x3_383 y)) :
    let iv := mkJacBox383 Ix1 Iy Ix3
    let J := jacobian net383 rates383 (state383 y)
    iv.a1.mem (rhA1 J) ∧ iv.a3.mem (rhA3 J) ∧ iv.det.mem J.det ∧ iv.rh.mem (rhA1 J * rhA2 J - rhA3 J) := by
  dsimp only [mkJacBox383]
  rcases jac383_entries (state383 y) with ⟨hj00, hj01, hj02, hj10, hj11, hj12, hj20, hj21, hj22⟩
  change jacobian net383 rates383 (state383 y) 0 0 = -335 * y at hj00
  change jacobian net383 rates383 (state383 y) 0 1 = 21 * x3_383 y - 335 * x1_383 y at hj01
  change jacobian net383 rates383 (state383 y) 0 2 = 21 * y at hj02
  change jacobian net383 rates383 (state383 y) 1 0 = 1 - 219 * y at hj10
  change jacobian net383 rates383 (state383 y) 1 1 = -(7 + 219 * x1_383 y) at hj11
  change jacobian net383 rates383 (state383 y) 1 2 = 150 at hj12
  change jacobian net383 rates383 (state383 y) 2 0 = 1 + 335 * y - 225 * x3_383 y at hj20
  change jacobian net383 rates383 (state383 y) 2 1 = 335 * x1_383 y at hj21
  change jacobian net383 rates383 (state383 y) 2 2 = -(150 + 225 * x1_383 y) at hj22
  have mj00 : (QIv.mul (QIv.const (-335)) Iy).mem (jacobian net383 rates383 (state383 y) 0 0) := by
    rw [hj00]; exact QIv.mem_mul (by simpa using QIv.mem_const (-335)) hy
  have mj01 : (QIv.sub (QIv.mul (QIv.const 21) Ix3) (QIv.mul (QIv.const 335) Ix1)).mem
      (jacobian net383 rates383 (state383 y) 0 1) := by
    rw [hj01]; exact QIv.mem_sub (QIv.mem_mul (by simpa using QIv.mem_const 21) hx3)
      (QIv.mem_mul (by simpa using QIv.mem_const 335) hx1)
  have mj02 : (QIv.mul (QIv.const 21) Iy).mem (jacobian net383 rates383 (state383 y) 0 2) := by
    rw [hj02]; exact QIv.mem_mul (by simpa using QIv.mem_const 21) hy
  have mj10 : (QIv.sub (QIv.const 1) (QIv.mul (QIv.const 219) Iy)).mem
      (jacobian net383 rates383 (state383 y) 1 0) := by
    rw [hj10]; exact QIv.mem_sub (by simpa using QIv.mem_const 1)
      (QIv.mem_mul (by simpa using QIv.mem_const 219) hy)
  have mj11 : (QIv.neg (QIv.add (QIv.const 7) (QIv.mul (QIv.const 219) Ix1))).mem
      (jacobian net383 rates383 (state383 y) 1 1) := by
    rw [hj11]; exact QIv.mem_neg (QIv.mem_add (by simpa using QIv.mem_const 7)
      (QIv.mem_mul (by simpa using QIv.mem_const 219) hx1))
  have mj12 : (QIv.const 150).mem (jacobian net383 rates383 (state383 y) 1 2) := by
    rw [hj12]; simpa using QIv.mem_const 150
  have mj20 : (QIv.sub (QIv.add (QIv.const 1) (QIv.mul (QIv.const 335) Iy)) (QIv.mul (QIv.const 225) Ix3)).mem
      (jacobian net383 rates383 (state383 y) 2 0) := by
    rw [hj20]; exact QIv.mem_sub (QIv.mem_add (by simpa using QIv.mem_const 1)
      (QIv.mem_mul (by simpa using QIv.mem_const 335) hy))
      (QIv.mem_mul (by simpa using QIv.mem_const 225) hx3)
  have mj21 : (QIv.mul (QIv.const 335) Ix1).mem (jacobian net383 rates383 (state383 y) 2 1) := by
    rw [hj21]; exact QIv.mem_mul (by simpa using QIv.mem_const 335) hx1
  have mj22 : (QIv.neg (QIv.add (QIv.const 150) (QIv.mul (QIv.const 225) Ix1))).mem
      (jacobian net383 rates383 (state383 y) 2 2) := by
    rw [hj22]; exact QIv.mem_neg (QIv.mem_add (by simpa using QIv.mem_const 150)
      (QIv.mem_mul (by simpa using QIv.mem_const 225) hx1))
  have ma1 := QIv.mem_neg (QIv.mem_add (QIv.mem_add mj00 mj11) mj22)
  have mm01 := QIv.mem_sub (QIv.mem_mul mj00 mj11) (QIv.mem_mul mj01 mj10)
  have mm02 := QIv.mem_sub (QIv.mem_mul mj00 mj22) (QIv.mem_mul mj02 mj20)
  have mm12 := QIv.mem_sub (QIv.mem_mul mj11 mj22) (QIv.mem_mul mj12 mj21)
  have ma2 := QIv.mem_add (QIv.mem_add mm01 mm02) mm12
  have hdet_eq : (jacobian net383 rates383 (state383 y)).det =
      (jacobian net383 rates383 (state383 y) 0 0 *
        (jacobian net383 rates383 (state383 y) 1 1 * jacobian net383 rates383 (state383 y) 2 2 -
         jacobian net383 rates383 (state383 y) 1 2 * jacobian net383 rates383 (state383 y) 2 1) -
       jacobian net383 rates383 (state383 y) 0 1 *
        (jacobian net383 rates383 (state383 y) 1 0 * jacobian net383 rates383 (state383 y) 2 2 -
         jacobian net383 rates383 (state383 y) 1 2 * jacobian net383 rates383 (state383 y) 2 0)) +
      jacobian net383 rates383 (state383 y) 0 2 *
        (jacobian net383 rates383 (state383 y) 1 0 * jacobian net383 rates383 (state383 y) 2 1 -
         jacobian net383 rates383 (state383 y) 1 1 * jacobian net383 rates383 (state383 y) 2 0) := by
    simp only [Matrix.det_fin_three, Fin.isValue]; ring
  have mdet := QIv.mem_add
    (QIv.mem_sub
      (QIv.mem_mul mj00 (QIv.mem_sub (QIv.mem_mul mj11 mj22) (QIv.mem_mul mj12 mj21)))
      (QIv.mem_mul mj01 (QIv.mem_sub (QIv.mem_mul mj10 mj22) (QIv.mem_mul mj12 mj20))))
    (QIv.mem_mul mj02 (QIv.mem_sub (QIv.mem_mul mj10 mj21) (QIv.mem_mul mj11 mj20)))
  rw [← hdet_eq] at mdet
  have ma3 := QIv.mem_neg mdet
  have mrh := QIv.mem_sub (QIv.mem_mul ma1 ma2) ma3
  exact ⟨ma1, ma3, mdet, mrh⟩

lemma exists_root_P383_of_sign_neg_pos {lo hi : ℚ} (hle : (lo : ℝ) ≤ (hi : ℝ))
    (hlo : P383 lo < 0) (hhi : 0 < P383 hi) :
    ∃ y : ℝ, (⟨lo, hi⟩ : QIv).mem y ∧ P383 y = 0 := by
  have hcont : Continuous P383 := by unfold P383; fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc (P383 lo) (P383 hi) := ⟨le_of_lt hlo, le_of_lt hhi⟩
  rcases intermediate_value_Icc hle hcont.continuousOn h0 with ⟨y, hy, hPy⟩
  exact ⟨y, hy, hPy⟩

lemma exists_root_P383_of_sign_pos_neg {lo hi : ℚ} (hle : (lo : ℝ) ≤ (hi : ℝ))
    (hlo : 0 < P383 lo) (hhi : P383 hi < 0) :
    ∃ y : ℝ, (⟨lo, hi⟩ : QIv).mem y ∧ P383 y = 0 := by
  have hcont : Continuous P383 := by unfold P383; fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc (P383 hi) (P383 lo) := ⟨le_of_lt hhi, le_of_lt hlo⟩
  rcases intermediate_value_Icc' hle hcont.continuousOn h0 with ⟨y, hy, hPy⟩
  exact ⟨y, hy, hPy⟩

/-- Helper to bound a fraction num / den using pure polynomial inequalities (no division blowup). -/
lemma mem_div_of_mul_bounds {a b : ℚ} {N D : ℝ} (hD : 0 < D)
    (hlo : (a : ℝ) * D ≤ N) (hhi : N ≤ (b : ℝ) * D) :
    (⟨a, b⟩ : QIv).mem (N / D) := by
  constructor
  · exact (le_div_iff₀ hD).mpr hlo
  · exact (div_le_iff₀ hD).mpr hhi

/-! ### Certification of all 5 steady states (3 exponentially stable + 2 unstable) -/

theorem exists_E1_stable :
    ∃ y : ℝ, (⟨9/1000, 91/10000⟩ : QIv).mem y ∧
      IsPosSteadyState net383 rates383 (state383 y) ∧
      IsNondegenerate net383 rates383 (state383 y) ∧
      IsExpStable net383 rates383 (state383 y) := by
  have ⟨y, hy, hP⟩ := exists_root_P383_of_sign_neg_pos (lo := 9/1000) (hi := 91/10000)
    (by norm_num) (by norm_num [P383]) (by norm_num [P383])
  have hyR : (9 / 1000 : ℝ) ≤ y ∧ y ≤ 91 / 10000 := by
    simpa [QIv.mem] using hy
  have hden : 0 < den383 y := by unfold den383; nlinarith
  have hss : IsPosSteadyState net383 rates383 (state383 y) :=
    steady_of_P383_zero (by linarith) (by linarith) (by nlinarith) hP
  have hx1 : (⟨1969/1000, 1991/1000⟩ : QIv).mem (x1_383 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den383; push_cast; nlinarith)
      (by unfold den383; push_cast; nlinarith)
  have hx3 : (⟨13/1000, 7/500⟩ : QIv).mem (x3_383 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den383; push_cast; nlinarith)
      (by unfold den383; push_cast; nlinarith)
  have hsound := jacBox383_sound hx1 hy hx3
  have ha1 : 0 < rhA1 (jacobian net383 rates383 (state383 y)) :=
    QIv.pos_of_lo_pos hsound.1 (by norm_num [mkJacBox383, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ha3 : 0 < rhA3 (jacobian net383 rates383 (state383 y)) :=
    QIv.pos_of_lo_pos hsound.2.1 (by norm_num [mkJacBox383, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have hrh : 0 < rhA1 (jacobian net383 rates383 (state383 y)) * rhA2 (jacobian net383 rates383 (state383 y)) -
      rhA3 (jacobian net383 rates383 (state383 y)) :=
    QIv.pos_of_lo_pos hsound.2.2.2 (by norm_num [mkJacBox383, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ⟨hnd, hst⟩ := isNondegenerate_and_expStable_of_jacobian (routh_hurwitz_stable _ ha1 ha3 hrh)
  exact ⟨y, hy, hss, hnd, hst⟩

theorem exists_E2_unstable :
    ∃ y : ℝ, (⟨33/1000, 17/500⟩ : QIv).mem y ∧
      IsPosSteadyState net383 rates383 (state383 y) ∧
      IsNondegenerate net383 rates383 (state383 y) ∧
      IsUnstable net383 rates383 (state383 y) := by
  have ⟨y, hy, hP⟩ := exists_root_P383_of_sign_pos_neg (lo := 33/1000) (hi := 17/500)
    (by norm_num) (by norm_num [P383]) (by norm_num [P383])
  have hyR : (33 / 1000 : ℝ) ≤ y ∧ y ≤ 17 / 500 := by
    simpa [QIv.mem] using hy
  have hden : 0 < den383 y := by unfold den383; nlinarith
  have hss : IsPosSteadyState net383 rates383 (state383 y) :=
    steady_of_P383_zero (by linarith) (by linarith) (by nlinarith) hP
  have hx1 : (⟨66/125, 109/200⟩ : QIv).mem (x1_383 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den383; push_cast; nlinarith)
      (by unfold den383; push_cast; nlinarith)
  have hx3 : (⟨23/1000, 13/500⟩ : QIv).mem (x3_383 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den383; push_cast; nlinarith)
      (by unfold den383; push_cast; nlinarith)
  have hsound := jacBox383_sound hx1 hy hx3
  have hdet : 0 < (jacobian net383 rates383 (state383 y)).det :=
    QIv.pos_of_lo_pos hsound.2.2.1 (by norm_num [mkJacBox383, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ⟨hnd, hun⟩ := isNondegenerate_and_unstable_of_jacobian (unstable_of_det_pos _ hdet)
  exact ⟨y, hy, hss, hnd, hun⟩

theorem exists_E3_stable :
    ∃ y : ℝ, (⟨23/100, 6/25⟩ : QIv).mem y ∧
      IsPosSteadyState net383 rates383 (state383 y) ∧
      IsNondegenerate net383 rates383 (state383 y) ∧
      IsExpStable net383 rates383 (state383 y) := by
  have ⟨y, hy, hP⟩ := exists_root_P383_of_sign_neg_pos (lo := 23/100) (hi := 6/25)
    (by norm_num) (by norm_num [P383]) (by norm_num [P383])
  have hyR : (23 / 100 : ℝ) ≤ y ∧ y ≤ 6 / 25 := by
    simpa [QIv.mem] using hy
  have hden : 0 < den383 y := by unfold den383; nlinarith
  have hss : IsPosSteadyState net383 rates383 (state383 y) :=
    steady_of_P383_zero (by linarith) (by linarith) (by nlinarith) hP
  have hx1 : (⟨19/250, 81/1000⟩ : QIv).mem (x1_383 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den383; push_cast; nlinarith)
      (by unfold den383; push_cast; nlinarith)
  have hx3 : (⟨7/200, 1/25⟩ : QIv).mem (x3_383 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den383; push_cast; nlinarith)
      (by unfold den383; push_cast; nlinarith)
  have hsound := jacBox383_sound hx1 hy hx3
  have ha1 : 0 < rhA1 (jacobian net383 rates383 (state383 y)) :=
    QIv.pos_of_lo_pos hsound.1 (by norm_num [mkJacBox383, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ha3 : 0 < rhA3 (jacobian net383 rates383 (state383 y)) :=
    QIv.pos_of_lo_pos hsound.2.1 (by norm_num [mkJacBox383, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have hrh : 0 < rhA1 (jacobian net383 rates383 (state383 y)) * rhA2 (jacobian net383 rates383 (state383 y)) -
      rhA3 (jacobian net383 rates383 (state383 y)) :=
    QIv.pos_of_lo_pos hsound.2.2.2 (by norm_num [mkJacBox383, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ⟨hnd, hst⟩ := isNondegenerate_and_expStable_of_jacobian (routh_hurwitz_stable _ ha1 ha3 hrh)
  exact ⟨y, hy, hss, hnd, hst⟩

theorem exists_E4_unstable :
    ∃ y : ℝ, (⟨397/50, 159/20⟩ : QIv).mem y ∧
      IsPosSteadyState net383 rates383 (state383 y) ∧
      IsNondegenerate net383 rates383 (state383 y) ∧
      IsUnstable net383 rates383 (state383 y) := by
  have ⟨y, hy, hP⟩ := exists_root_P383_of_sign_pos_neg (lo := 397/50) (hi := 159/20)
    (by norm_num) (by norm_num [P383]) (by norm_num [P383])
  have hyR : (397 / 50 : ℝ) ≤ y ∧ y ≤ 159 / 20 := by
    simpa [QIv.mem] using hy
  have hden : 0 < den383 y := by unfold den383; nlinarith
  have hss : IsPosSteadyState net383 rates383 (state383 y) :=
    steady_of_P383_zero (by linarith) (by linarith) (by nlinarith) hP
  have hx1 : (⟨23/250, 47/500⟩ : QIv).mem (x1_383 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den383; push_cast; nlinarith)
      (by unfold den383; push_cast; nlinarith)
  have hx3 : (⟨1447/1000, 729/500⟩ : QIv).mem (x3_383 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den383; push_cast; nlinarith)
      (by unfold den383; push_cast; nlinarith)
  have hsound := jacBox383_sound hx1 hy hx3
  have hdet : 0 < (jacobian net383 rates383 (state383 y)).det :=
    QIv.pos_of_lo_pos hsound.2.2.1 (by norm_num [mkJacBox383, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ⟨hnd, hun⟩ := isNondegenerate_and_unstable_of_jacobian (unstable_of_det_pos _ hdet)
  exact ⟨y, hy, hss, hnd, hun⟩

theorem exists_E5_stable :
    ∃ y : ℝ, (⟨951/100, 238/25⟩ : QIv).mem y ∧
      IsPosSteadyState net383 rates383 (state383 y) ∧
      IsNondegenerate net383 rates383 (state383 y) ∧
      IsExpStable net383 rates383 (state383 y) := by
  have ⟨y, hy, hP⟩ := exists_root_P383_of_sign_neg_pos (lo := 951/100) (hi := 238/25)
    (by norm_num) (by norm_num [P383]) (by norm_num [P383])
  have hyR : (951 / 100 : ℝ) ≤ y ∧ y ≤ 238 / 25 := by
    simpa [QIv.mem] using hy
  have hden : 0 < den383 y := by unfold den383; nlinarith
  have hss : IsPosSteadyState net383 rates383 (state383 y) :=
    steady_of_P383_zero (by linarith) (by linarith) (by nlinarith) hP
  have hx1 : (⟨57/250, 231/1000⟩ : QIv).mem (x1_383 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den383; push_cast; nlinarith)
      (by unfold den383; push_cast; nlinarith)
  have hx3 : (⟨3609/1000, 3647/1000⟩ : QIv).mem (x3_383 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den383; push_cast; nlinarith)
      (by unfold den383; push_cast; nlinarith)
  have hsound := jacBox383_sound hx1 hy hx3
  have ha1 : 0 < rhA1 (jacobian net383 rates383 (state383 y)) :=
    QIv.pos_of_lo_pos hsound.1 (by norm_num [mkJacBox383, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ha3 : 0 < rhA3 (jacobian net383 rates383 (state383 y)) :=
    QIv.pos_of_lo_pos hsound.2.1 (by norm_num [mkJacBox383, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have hrh : 0 < rhA1 (jacobian net383 rates383 (state383 y)) * rhA2 (jacobian net383 rates383 (state383 y)) -
      rhA3 (jacobian net383 rates383 (state383 y)) :=
    QIv.pos_of_lo_pos hsound.2.2.2 (by norm_num [mkJacBox383, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ⟨hnd, hst⟩ := isNondegenerate_and_expStable_of_jacobian (routh_hurwitz_stable _ ha1 ha3 hrh)
  exact ⟨y, hy, hss, hnd, hst⟩

/-- Converse elimination for `net383` at `rates383`: EVERY positive steady state `x` has
    `den383 (x 1) ≠ 0`, `x = state383 (x 1)`, and `P383 (x 1) = 0`. -/
lemma steady_state_elim_383 (x : Fin 3 → ℝ) (hss : IsPosSteadyState net383 rates383 x) :
    den383 (x 1) ≠ 0 ∧ x = state383 (x 1) ∧ P383 (x 1) = 0 := by
  have hx1 : 0 < x 1 := hss.1 1
  have hf1 : 6 - 335 * x 0 * x 1 + 21 * x 1 * x 2 = 0 := by
    have h := hss.2 0; rw [rhs383_0] at h; exact h
  have hf2 : x 0 - 7 * x 1 + 150 * x 2 - 219 * x 0 * x 1 = 0 := by
    have h := hss.2 1; rw [rhs383_1] at h; exact h
  have hf3 : x 0 - 150 * x 2 + 335 * x 0 * x 1 - 225 * x 0 * x 2 = 0 := by
    have h := hss.2 2; rw [rhs383_2] at h; exact h
  have heq_x2 : den383 (x 1) * x 2 = 2345 * x 1 ^ 2 + 1314 * x 1 - 6 := by
    unfold den383
    linear_combination (1 - 219 * x 1) * hf1 + (335 * x 1) * hf2
  have hden_ne : den383 (x 1) ≠ 0 := by
    intro hden0
    have hlin0 : 50271 - 4599 * x 1 = 0 :=
      (mul_eq_zero.mp hden0).resolve_left (ne_of_gt hx1)
    have hrhs0 : 2345 * x 1 ^ 2 + 1314 * x 1 - 6 = 0 := by
      rw [← heq_x2, hden0]; ring
    nlinarith
  have hx2_eq : x 2 = x3_383 (x 1) := by
    unfold x3_383
    rw [eq_div_iff hden_ne]
    linarith
  have hx0_mul : den383 (x 1) * x 0 = 900 + 147 * x 1 ^ 2 := by
    have hmul : 335 * (den383 (x 1) * x 0 - (900 + 147 * x 1 ^ 2)) = 0 := by
      have heq' : x 1 * (50271 - 4599 * x 1) * x 2 = 2345 * x 1 ^ 2 + 1314 * x 1 - 6 := heq_x2
      unfold den383
      linear_combination -(50271 - 4599 * x 1) * hf1 + 21 * heq'
    linarith
  have hx0_eq : x 0 = x1_383 (x 1) := by
    unfold x1_383
    rw [eq_div_iff hden_ne]
    linarith
  have hx_eq : x = state383 (x 1) := by
    funext i
    fin_cases i
    · exact hx0_eq
    · rfl
    · exact hx2_eq
  have hP : P383 (x 1) = 0 := by
    have h13 : (den383 (x 1) * x 0) * (den383 (x 1) * x 2) =
        (900 + 147 * x 1 ^ 2) * (2345 * x 1 ^ 2 + 1314 * x 1 - 6) := by
      rw [hx0_mul, heq_x2]
    have h9 : 9 * P383 (x 1) = 0 := by
      have hd : den383 (x 1) = x 1 * (50271 - 4599 * x 1) := rfl
      unfold P383
      linear_combination -den383 (x 1) ^ 2 * hf3 +
        (1 + 335 * x 1) * den383 (x 1) * hx0_mul -
        150 * den383 (x 1) * heq_x2 -
        225 * h13 +
        ((900 + 147 * x 1 ^ 2) * (1 + 335 * x 1) -
          150 * (2345 * x 1 ^ 2 + 1314 * x 1 - 6)) * hd
    linarith
  exact ⟨hden_ne, hx_eq, hP⟩

/-- MAIN THEOREM 1 (BKK-tight tristability in (3, 8, 3) quadratic zero-one networks):
    There exists a full-dimensional (3, 8, 3) quadratic zero-one reaction network with strictly
    positive integer rate constants admitting **exact** 5 pairwise-distinct nondegenerate positive
    steady states (matching the BKK upper bound of 5, with completeness proved in Lean), of which
    3 are exponentially stable and 2 are unstable with respect to Mathlib's `fderiv`. -/
theorem main_tristable_383 :
    (stoichMatrix net383).rank = 3 ∧
    (∀ j : Fin 8, 0 < rates383 j) ∧
    ∃ E : Fin 5 → (Fin 3 → ℝ),
      (∀ a b : Fin 5, a < b → E a 1 < E b 1) ∧
      (∀ i : Fin 5, IsPosSteadyState net383 rates383 (E i)) ∧
      (∀ x : Fin 3 → ℝ, IsPosSteadyState net383 rates383 x → ∃ i : Fin 5, x = E i) ∧
      (∀ i : Fin 5, IsNondegenerate net383 rates383 (E i)) ∧
      IsExpStable net383 rates383 (E 0) ∧
      IsUnstable net383 rates383 (E 1) ∧
      IsExpStable net383 rates383 (E 2) ∧
      IsUnstable net383 rates383 (E 3) ∧
      IsExpStable net383 rates383 (E 4) := by
  rcases exists_E1_stable with ⟨y1, hy1, hss1, hnd1, hst1⟩
  rcases exists_E2_unstable with ⟨y2, hy2, hss2, hnd2, hun2⟩
  rcases exists_E3_stable with ⟨y3, hy3, hss3, hnd3, hst3⟩
  rcases exists_E4_unstable with ⟨y4, hy4, hss4, hnd4, hun4⟩
  rcases exists_E5_stable with ⟨y5, hy5, hss5, hnd5, hst5⟩
  have h12 : y1 < y2 := by
    have a := hy1.2; have b := hy2.1; norm_num at a b; linarith
  have h23 : y2 < y3 := by
    have a := hy2.2; have b := hy3.1; norm_num at a b; linarith
  have h34 : y3 < y4 := by
    have a := hy3.2; have b := hy4.1; norm_num at a b; linarith
  have h45 : y4 < y5 := by
    have a := hy4.2; have b := hy5.1; norm_num at a b; linarith
  let E : Fin 5 → (Fin 3 → ℝ)
    | 0 => state383 y1
    | 1 => state383 y2
    | 2 => state383 y3
    | 3 => state383 y4
    | 4 => state383 y5
  refine ⟨stoichMatrix_net383_rank, rates383_pos, E, ?_, ?_, ?_, ?_, hst1, hun2, hst3, hun4, hst5⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | (dsimp only [E, state383]; linarith)
  · intro i
    fin_cases i
    · exact hss1
    · exact hss2
    · exact hss3
    · exact hss4
    · exact hss5
  · intro x hssx
    have ⟨_, hxeq, hPx⟩ := steady_state_elim_383 x hssx
    have hP1 : P383 y1 = 0 := (steady_state_elim_383 (state383 y1) hss1).2.2
    have hP2 : P383 y2 = 0 := (steady_state_elim_383 (state383 y2) hss2).2.2
    have hP3 : P383 y3 = 0 := (steady_state_elim_383 (state383 y3) hss3).2.2
    have hP4 : P383 y4 = 0 := (steady_state_elim_383 (state383 y4) hss4).2.2
    have hP5 : P383 y5 = 0 := (steady_state_elim_383 (state383 y5) hss5).2.2
    have hmem := quintic_five_roots_exhaust
      (a5 := 25164195) (a4 := -446117413) (a3 := 2022114507)
      (a2 := -529483350) (a1 := 19510800) (a0 := -135000)
      (r1 := y1) (r2 := y2) (r3 := y3) (r4 := y4) (r5 := y5) (y := x 1)
      (by norm_num)
      (ne_of_lt h12) (ne_of_lt (by linarith)) (ne_of_lt (by linarith)) (ne_of_lt (by linarith))
      (ne_of_lt h23) (ne_of_lt (by linarith)) (ne_of_lt (by linarith))
      (ne_of_lt h34) (ne_of_lt (by linarith)) (ne_of_lt h45)
      (by unfold P383 at hP1; linarith)
      (by unfold P383 at hP2; linarith)
      (by unfold P383 at hP3; linarith)
      (by unfold P383 at hP4; linarith)
      (by unfold P383 at hP5; linarith)
      (by unfold P383 at hPx; linarith)
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, hxeq⟩
    · exact ⟨1, hxeq⟩
    · exact ⟨2, hxeq⟩
    · exact ⟨3, hxeq⟩
    · exact ⟨4, hxeq⟩
  · intro i
    fin_cases i
    · exact hnd1
    · exact hnd2
    · exact hnd3
    · exact hnd4
    · exact hnd5

/-! ### Exact algebraic obstruction when dropping reaction 6 (κ₆ = 0, (3, 7, 3) subnetwork) -/

/-- When κ₆ = 0 (dropping X1+X2 -> X2+X3), the degree-5 elimination polynomial has coefficients
    c₄ = k₃ k₅ k₈ (k₃ k₇ - 2 k₄ k₅) and c₂ = -k₁ (k₂ k₃ k₇ k₈ - 2 k₂ k₄ k₅ k₈ - k₃ k₄ k₅ k₇).
    For all strictly positive rate constants, c₄ and c₂ can never both be negative, blocking
    Descartes sign alternation (+,-,+,-,+,-) and capping the 7-reaction subnetwork at ≤ 3 roots. -/
theorem obstruction_k6_zero {k1 k2 k3 k4 k5 k7 k8 : ℝ}
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4)
    (hk5 : 0 < k5) (hk7 : 0 < k7) (hk8 : 0 < k8) :
    ¬ (k3 * k5 * k8 * (k3 * k7 - 2 * k4 * k5) < 0 ∧
       -k1 * (k2 * k3 * k7 * k8 - 2 * k2 * k4 * k5 * k8 - k3 * k4 * k5 * k7) < 0) := by
  rintro ⟨hc4, hc2⟩
  have hA : k3 * k7 - 2 * k4 * k5 < 0 := by
    nlinarith [mul_pos (mul_pos hk3 hk5) hk8]
  have hB : 0 < k2 * k3 * k7 * k8 - 2 * k2 * k4 * k5 * k8 - k3 * k4 * k5 * k7 := by
    nlinarith
  have hfactor : k2 * k3 * k7 * k8 - 2 * k2 * k4 * k5 * k8 = (k2 * k8) * (k3 * k7 - 2 * k4 * k5) := by
    ring
  have hneg1 : k2 * k3 * k7 * k8 - 2 * k2 * k4 * k5 * k8 < 0 := by
    rw [hfactor]
    nlinarith [mul_pos hk2 hk8]
  have hpos2 : 0 < k3 * k4 * k5 * k7 := by positivity
  linarith

/-- **Elementary Vieta Lemma (no Descartes' rule required):**
    If a degree-5 real polynomial `c5*x^5 + c4*x^4 + c3*x^3 + c2*x^2 + c1*x + c0`
    with `c5 > 0` and `c0 < 0` admits four pairwise-distinct strictly positive real roots,
    then its fifth root is also strictly positive and necessarily `c4 < 0 ∧ c2 < 0`. -/
theorem quintic_four_pos_roots_neg_c4_c2 {c5 c4 c3 c2 c1 c0 r1 r2 r3 r4 : ℝ}
    (hc5 : 0 < c5) (hc0 : c0 < 0)
    (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3) (hr4 : 0 < r4)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h14 : r1 ≠ r4)
    (h23 : r2 ≠ r3) (h24 : r2 ≠ r4) (h34 : r3 ≠ r4)
    (hp1 : c5 * r1 ^ 5 + c4 * r1 ^ 4 + c3 * r1 ^ 3 + c2 * r1 ^ 2 + c1 * r1 + c0 = 0)
    (hp2 : c5 * r2 ^ 5 + c4 * r2 ^ 4 + c3 * r2 ^ 3 + c2 * r2 ^ 2 + c1 * r2 + c0 = 0)
    (hp3 : c5 * r3 ^ 5 + c4 * r3 ^ 4 + c3 * r3 ^ 3 + c2 * r3 ^ 2 + c1 * r3 + c0 = 0)
    (hp4 : c5 * r4 ^ 5 + c4 * r4 ^ 4 + c3 * r4 ^ 3 + c2 * r4 ^ 2 + c1 * r4 + c0 = 0) :
    c4 < 0 ∧ c2 < 0 := by
  have hs4_pos : 0 < r1 * r2 * r3 * r4 := by positivity
  obtain ⟨r5, hr5_pos, hr5_mul⟩ : ∃ r5 : ℝ, 0 < r5 ∧ c5 * (r1 * r2 * r3 * r4) * r5 = -c0 :=
    ⟨-c0 / (c5 * (r1 * r2 * r3 * r4)),
     div_pos (by linarith) (mul_pos hc5 hs4_pos),
     by field_simp [ne_of_gt hc5, ne_of_gt hs4_pos]⟩
  obtain ⟨s1, hs1⟩ : ∃ s1 : ℝ, s1 = r1 + r2 + r3 + r4 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : ℝ, s2 = r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4 := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ s3 : ℝ, s3 = r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4 := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ s4 : ℝ, s4 = r1 * r2 * r3 * r4 := ⟨_, rfl⟩
  obtain ⟨d3, hd3_def⟩ : ∃ d3 : ℝ, d3 = c4 + c5 * (s1 + r5) := ⟨_, rfl⟩
  obtain ⟨d2, hd2_def⟩ : ∃ d2 : ℝ, d2 = c3 - c5 * (s2 + s1 * r5) := ⟨_, rfl⟩
  obtain ⟨d1, hd1_def⟩ : ∃ d1 : ℝ, d1 = c2 + c5 * (s3 + s2 * r5) := ⟨_, rfl⟩
  obtain ⟨d0, hd0_def⟩ : ∃ d0 : ℝ, d0 = c1 - c5 * (s4 + s3 * r5) := ⟨_, rfl⟩
  have hfac : ∀ x : ℝ,
      (x - r1) * (x - r2) * (x - r3) * (x - r4) * (x - r5) =
      x ^ 5 - (s1 + r5) * x ^ 4 + (s2 + s1 * r5) * x ^ 3 - (s3 + s2 * r5) * x ^ 2 +
      (s4 + s3 * r5) * x - s4 * r5 := by
    intro x; rw [hs1, hs2, hs3, hs4]; ring
  have hQ : ∀ x : ℝ,
      x * (d3 * x ^ 3 + d2 * x ^ 2 + d1 * x + d0) =
      (c5 * x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0) -
      c5 * ((x - r1) * (x - r2) * (x - r3) * (x - r4) * (x - r5)) := by
    intro x
    rw [hfac x, hd3_def, hd2_def, hd1_def, hd0_def]
    have hc0_eq : c5 * s4 * r5 = -c0 := by rw [hs4]; exact hr5_mul
    linear_combination -hc0_eq
  have hR : ∀ x : ℝ,
      0 < x →
      c5 * x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0 →
      (x - r1) * (x - r2) * (x - r3) * (x - r4) = 0 →
      d3 * x ^ 3 + d2 * x ^ 2 + d1 * x + d0 = 0 := by
    intro x hx hpx hprod
    have h := hQ x
    rw [hpx] at h
    have h0 : x * (d3 * x ^ 3 + d2 * x ^ 2 + d1 * x + d0) = 0 := by
      rw [h]; linear_combination -c5 * (x - r5) * hprod
    exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hx)
  have hR1 := hR r1 hr1 hp1 (by ring)
  have hR2 := hR r2 hr2 hp2 (by ring)
  have hR3 := hR r3 hr3 hp3 (by ring)
  have hR4 := hR r4 hr4 hp4 (by ring)
  obtain ⟨hd3, _, hd1, _⟩ := cubic_four_roots_zero h12 h13 h14 h23 h24 h34 hR1 hR2 hR3 hR4
  have hs1_pos : 0 < s1 + r5 := by rw [hs1]; positivity
  have hs3_pos : 0 < s3 + s2 * r5 := by rw [hs2, hs3]; positivity
  have hmul1 : 0 < c5 * (s1 + r5) := mul_pos hc5 hs1_pos
  have hmul2 : 0 < c5 * (s3 + s2 * r5) := mul_pos hc5 hs3_pos
  exact ⟨by linarith, by linarith⟩

/-- The 7-reaction `(3, 7, 3)` subnetwork obtained by dropping reaction 6 (`X1+X2 -> X2+X3`)
    from `net383`. -/
def reactantSub7 : Fin 7 → Fin 3 → ℕ
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 0, 1]
  | 4 => ![1, 1, 0]
  | 5 => ![1, 0, 1]
  | 6 => ![0, 1, 1]

def productSub7 : Fin 7 → Fin 3 → ℕ
  | 0 => ![1, 0, 0]
  | 1 => ![1, 1, 1]
  | 2 => ![0, 0, 0]
  | 3 => ![0, 1, 0]
  | 4 => ![0, 0, 1]
  | 5 => ![1, 0, 0]
  | 6 => ![1, 1, 1]

def net383Sub7 : ZeroOneQuadNetwork 7 where
  reactant := reactantSub7
  product := productSub7
  reactant_zero_one := by intro j i; fin_cases j <;> fin_cases i <;> decide
  product_zero_one := by intro j i; fin_cases j <;> fin_cases i <;> decide
  quadratic := by intro j; fin_cases j <;> decide
  has_quadratic := ⟨4, by decide⟩
  nontrivial := by
    intro j h
    fin_cases j
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 2) (by decide)
    · exact absurd (congrFun h 0) (by decide)

/-- Every positive steady state of `net383Sub7` with positive rates `κ` has nonzero denominator
    `D(x₂) = k₂ k₈ + k₄ k₅ - k₅ k₈ x₂`, uniquely determined `(x₁, x₃)` as functions of `x₂`,
    and satisfies the parametric quintic `P_{k₆=0}(x₂) = 0`. -/
lemma sub7_steady_state_elim (κ : Fin 7 → ℝ) (hκ : ∀ j : Fin 7, 0 < κ j)
    (x : Fin 3 → ℝ) (hss : IsPosSteadyState net383Sub7 κ x) :
    let k1 := κ 0; let k2 := κ 1; let k3 := κ 2; let k4 := κ 3
    let k5 := κ 4; let k7 := κ 5; let k8 := κ 6
    let D := k2 * k8 + k4 * k5 - k5 * k8 * x 1
    D ≠ 0 ∧
    x 2 = (k3 * k5 * x 1 ^ 2 + k1 * k5 * x 1 - k1 * k2) / (x 1 * D) ∧
    x 0 = (k1 * k4 + k3 * k8 * x 1 ^ 2) / (x 1 * D) ∧
    (k3 * k5 ^ 2 * k8 ^ 2) * x 1 ^ 5 +
    (k3 * k5 * k8 * (k3 * k7 - 2 * k4 * k5)) * x 1 ^ 4 +
    (k3 * (k1 * k5 * k7 * k8 - k2 ^ 2 * k8 ^ 2 + k4 ^ 2 * k5 ^ 2)) * x 1 ^ 3 +
    (-k1 * (k2 * k3 * k7 * k8 - 2 * k2 * k4 * k5 * k8 - k3 * k4 * k5 * k7)) * x 1 ^ 2 +
    (k1 * k4 * (k1 * k5 * k7 - 2 * k2 ^ 2 * k8 - 2 * k2 * k4 * k5)) * x 1 +
    (-k1 ^ 2 * k2 * k4 * k7) = 0 := by
  have hk1 := hκ 0; have hk2 := hκ 1; have hk3 := hκ 2; have hk4 := hκ 3
  have hk5 := hκ 4; have hk7 := hκ 5; have hk8 := hκ 6
  have hx0 : 0 < x 0 := hss.1 0
  have hx1 : 0 < x 1 := hss.1 1
  have hx2 : 0 < x 2 := hss.1 2
  have hf1 : κ 0 - κ 4 * x 0 * x 1 + κ 6 * x 1 * x 2 = 0 := by
    have h := hss.2 0
    simp [massActionRHS, Fin.sum_univ_seven, stoichMatrix, monomial, net383Sub7,
      reactantSub7, productSub7] at h
    linarith
  have hf2 : κ 1 * x 0 - κ 2 * x 1 + κ 3 * x 2 - κ 4 * x 0 * x 1 = 0 := by
    have h := hss.2 1
    simp [massActionRHS, Fin.sum_univ_seven, stoichMatrix, monomial, net383Sub7,
      reactantSub7, productSub7] at h
    linarith
  have hf3 : κ 1 * x 0 - κ 3 * x 2 + κ 4 * x 0 * x 1 - κ 5 * x 0 * x 2 = 0 := by
    have h := hss.2 2
    simp [massActionRHS, Fin.sum_univ_seven, stoichMatrix, monomial, net383Sub7,
      reactantSub7, productSub7] at h
    linarith
  have heq_x2 : x 1 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1) * x 2 =
      κ 2 * κ 4 * x 1 ^ 2 + κ 0 * κ 4 * x 1 - κ 0 * κ 1 := by
    linear_combination (κ 1 - κ 4 * x 1) * hf1 + (κ 4 * x 1) * hf2
  have hD_ne : κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1 ≠ 0 := by
    intro hD0
    have hrhs0 : κ 2 * κ 4 * x 1 ^ 2 + κ 0 * κ 4 * x 1 - κ 0 * κ 1 = 0 := by
      rw [← heq_x2, hD0]; ring
    have hpos : 0 < κ 6 * (κ 2 * κ 4 * x 1 ^ 2) + κ 0 * κ 3 * κ 4 := by positivity
    have hid : κ 6 * (κ 2 * κ 4 * x 1 ^ 2 + κ 0 * κ 4 * x 1 - κ 0 * κ 1) =
        κ 6 * (κ 2 * κ 4 * x 1 ^ 2) + κ 0 * κ 3 * κ 4 - κ 0 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1) := by
      ring
    rw [hrhs0, hD0] at hid
    linarith
  have hx1D_ne : x 1 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hx1) hD_ne
  have hx2_eq : x 2 = (κ 2 * κ 4 * x 1 ^ 2 + κ 0 * κ 4 * x 1 - κ 0 * κ 1) /
      (x 1 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1)) := by
    rw [eq_div_iff hx1D_ne]; linarith
  have hx0_mul : x 1 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1) * x 0 =
      κ 0 * κ 3 + κ 2 * κ 6 * x 1 ^ 2 := by
    have hmul : κ 4 * (x 1 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1) * x 0 -
        (κ 0 * κ 3 + κ 2 * κ 6 * x 1 ^ 2)) = 0 := by
      linear_combination -(κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1) * hf1 + κ 6 * heq_x2
    linarith [(mul_eq_zero.mp hmul).resolve_left (ne_of_gt hk5)]
  have hx0_eq : x 0 = (κ 0 * κ 3 + κ 2 * κ 6 * x 1 ^ 2) /
      (x 1 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1)) := by
    rw [eq_div_iff hx1D_ne]; linarith
  refine ⟨hD_ne, hx2_eq, hx0_eq, ?_⟩
  have hpoly_mul :
      -(x 1 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1)) ^ 2 *
        (κ 1 * x 0 - κ 3 * x 2 + κ 4 * x 0 * x 1 - κ 5 * x 0 * x 2) =
      (κ 2 * κ 4 ^ 2 * κ 6 ^ 2) * x 1 ^ 5 +
      (κ 2 * κ 4 * κ 6 * (κ 2 * κ 5 - 2 * κ 3 * κ 4)) * x 1 ^ 4 +
      (κ 2 * (κ 0 * κ 4 * κ 5 * κ 6 - κ 1 ^ 2 * κ 6 ^ 2 + κ 3 ^ 2 * κ 4 ^ 2)) * x 1 ^ 3 +
      (-κ 0 * (κ 1 * κ 2 * κ 5 * κ 6 - 2 * κ 1 * κ 3 * κ 4 * κ 6 - κ 2 * κ 3 * κ 4 * κ 5)) * x 1 ^ 2 +
      (κ 0 * κ 3 * (κ 0 * κ 4 * κ 5 - 2 * κ 1 ^ 2 * κ 6 - 2 * κ 1 * κ 3 * κ 4)) * x 1 +
      (-κ 0 ^ 2 * κ 1 * κ 3 * κ 5) := by
    have hrewrite :
        -(x 1 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1)) ^ 2 *
          (κ 1 * x 0 - κ 3 * x 2 + κ 4 * x 0 * x 1 - κ 5 * x 0 * x 2) =
        -(x 1 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1)) *
          ((κ 1 + κ 4 * x 1) * (x 1 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1) * x 0) -
           κ 3 * (x 1 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1) * x 2)) +
        κ 5 * (x 1 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1) * x 0) *
              (x 1 * (κ 1 * κ 6 + κ 3 * κ 4 - κ 4 * κ 6 * x 1) * x 2) := by
      ring
    rw [hrewrite, hx0_mul, heq_x2]
    ring
  rw [← hpoly_mul, hf3]
  ring

/-- **Complete End-to-End Algebraic Obstruction for the `κ₆ = 0` Subnetwork (Theorem):**
    For ALL strictly positive rate constants `κ : Fin 7 → ℝ`, the 7-reaction subnetwork
    `net383Sub7` (`G₈ \ {X₁+X₂ → X₂+X₃}`) admits at most 3 pairwise-distinct positive
    steady states — proved directly from the mass-action ODEs with zero external axioms
    or paper gaps. -/
theorem no_four_pos_steady_states_sub7 (κ : Fin 7 → ℝ) (hκ : ∀ j : Fin 7, 0 < κ j) :
    ¬ ∃ E : Fin 4 → (Fin 3 → ℝ),
        (∀ a b : Fin 4, a ≠ b → E a ≠ E b) ∧
        (∀ i : Fin 4, IsPosSteadyState net383Sub7 κ (E i)) := by
  rintro ⟨E, hdist, hss⟩
  have hE := fun i => sub7_steady_state_elim κ hκ (E i) (hss i)
  have hy_ne : ∀ a b : Fin 4, a ≠ b → E a 1 ≠ E b 1 := by
    intro a b hab heq
    apply hdist a b hab
    funext idx
    fin_cases idx
    · change E a 0 = E b 0; rw [(hE a).2.2.1, (hE b).2.2.1, heq]
    · exact heq
    · change E a 2 = E b 2; rw [(hE a).2.1, (hE b).2.1, heq]
  have hk1 := hκ 0; have hk2 := hκ 1; have hk3 := hκ 2; have hk4 := hκ 3
  have hk5 := hκ 4; have hk7 := hκ 5; have hk8 := hκ 6
  have hc5 : 0 < κ 2 * κ 4 ^ 2 * κ 6 ^ 2 := by positivity
  have hc0 : -κ 0 ^ 2 * κ 1 * κ 3 * κ 5 < 0 := by
    have : 0 < κ 0 ^ 2 * κ 1 * κ 3 * κ 5 := by positivity
    linarith
  have hneg := quintic_four_pos_roots_neg_c4_c2 hc5 hc0
    ((hss 0).1 1) ((hss 1).1 1) ((hss 2).1 1) ((hss 3).1 1)
    (hy_ne 0 1 (by decide)) (hy_ne 0 2 (by decide)) (hy_ne 0 3 (by decide))
    (hy_ne 1 2 (by decide)) (hy_ne 1 3 (by decide)) (hy_ne 2 3 (by decide))
    (hE 0).2.2.2 (hE 1).2.2.2 (hE 2).2.2.2 (hE 3).2.2.2
  exact obstruction_k6_zero hk1 hk2 hk3 hk4 hk5 hk7 hk8 hneg

end CRNT.Tristable383
