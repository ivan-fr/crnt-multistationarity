import CRNT.Definitions

namespace CRNT.FourStates373

/-- The 7 pairwise-distinct quadratic reactant complexes of our (3, 7, 3) network:
    0: 0, 1: X1, 2: X2, 3: X3, 4: X1+X2, 5: X1+X3, 6: X2+X3. -/
def reactant373 : Fin 7 → Fin 3 → ℕ
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 0, 1]
  | 4 => ![1, 1, 0]
  | 5 => ![1, 0, 1]
  | 6 => ![0, 1, 1]

/-- The 7 product complexes of our (3, 7, 3) network:
    0: X1+X2+X3, 1: X2+X3, 2: X3, 3: 0, 4: 0, 5: X1+X2+X3, 6: X1+X2+X3. -/
def product373 : Fin 7 → Fin 3 → ℕ
  | 0 => ![1, 1, 1]
  | 1 => ![0, 1, 1]
  | 2 => ![0, 0, 1]
  | 3 => ![0, 0, 0]
  | 4 => ![0, 0, 0]
  | 5 => ![1, 1, 1]
  | 6 => ![1, 1, 1]

/-- The (3, 7, 3) quadratic zero-one reaction network (7 distinct reactants). -/
def net373 : ZeroOneQuadNetwork 7 where
  reactant := reactant373
  product := product373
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
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 2) (by decide)
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 1) (by decide)
    · exact absurd (congrFun h 0) (by decide)

/-- Exact positive integer rate constants κ = (724, 4959, 41, 17147, 9, 50, 55). -/
def rates373 : Fin 7 → ℝ
  | 0 => 724
  | 1 => 4959
  | 2 => 41
  | 3 => 17147
  | 4 => 9
  | 5 => 50
  | 6 => 55

lemma rates373_pos : ∀ j : Fin 7, 0 < rates373 j := by
  intro j
  fin_cases j <;> norm_num [rates373]

/-- The stoichiometric matrix of net373 has full rank 3. -/
theorem stoichMatrix_net373_rank : (stoichMatrix net373).rank = 3 := by
  let B : Matrix (Fin 7) (Fin 3) ℝ := fun j k =>
    match j, k with
    | 6, 0 => 1
    | 5, 1 => 1
    | 3, 2 => -1
    | _, _ => 0
  apply rank_eq_three_of_right_inv _ B
  ext i k
  fin_cases i <;> fin_cases k <;>
    (rw [Matrix.mul_apply, Matrix.one_apply];
     simp [Fin.sum_univ_seven, stoichMatrix, net373, reactant373, product373, B])

/-! ### Explicit ODE vector field and Jacobian formulas -/

lemma rhs373_0 (x : Fin 3 → ℝ) :
    massActionRHS net373 rates373 x 0 = 724 - 4959 * x 0 - 9 * x 0 * x 1 + 55 * x 1 * x 2 := by
  simp [massActionRHS, Fin.sum_univ_seven, stoichMatrix, monomial, net373, reactant373, product373,
    rates373]
  ring

lemma rhs373_1 (x : Fin 3 → ℝ) :
    massActionRHS net373 rates373 x 1 =
      724 + 4959 * x 0 - 41 * x 1 - 9 * x 0 * x 1 + 50 * x 0 * x 2 := by
  simp [massActionRHS, Fin.sum_univ_seven, stoichMatrix, monomial, net373, reactant373, product373,
    rates373]
  ring

lemma rhs373_2 (x : Fin 3 → ℝ) :
    massActionRHS net373 rates373 x 2 = 724 + 4959 * x 0 + 41 * x 1 - 17147 * x 2 := by
  simp [massActionRHS, Fin.sum_univ_seven, stoichMatrix, monomial, net373, reactant373, product373,
    rates373]
  ring

lemma jac373_entries (x : Fin 3 → ℝ) :
    jacobian net373 rates373 x 0 0 = -(4959 + 9 * x 1) ∧
    jacobian net373 rates373 x 0 1 = 55 * x 2 - 9 * x 0 ∧
    jacobian net373 rates373 x 0 2 = 55 * x 1 ∧
    jacobian net373 rates373 x 1 0 = 4959 - 9 * x 1 + 50 * x 2 ∧
    jacobian net373 rates373 x 1 1 = -(41 + 9 * x 0) ∧
    jacobian net373 rates373 x 1 2 = 50 * x 0 ∧
    jacobian net373 rates373 x 2 0 = 4959 ∧
    jacobian net373 rates373 x 2 1 = 41 ∧
    jacobian net373 rates373 x 2 2 = -17147 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [jacobian, Fin.sum_univ_seven, stoichMatrix, dMonomial, net373, reactant373, product373,
      rates373]; try ring)

/-! ### Radical-free exact rational reduction to a degree-4 univariate polynomial -/

def den373 (y : ℝ) : ℝ := 85031973 - 118422 * y
noncomputable def x1_373 (y : ℝ) : ℝ := (12414428 + 39820 * y + 2255 * y ^ 2) / den373 y
noncomputable def x3_373 (y : ℝ) : ℝ := (724 + 4959 * x1_373 y + 41 * y) / 17147
noncomputable def state373 (y : ℝ) : Fin 3 → ℝ
  | 0 => x1_373 y
  | 1 => y
  | 2 => x3_373 y

def P373 (y : ℝ) : ℝ :=
  271664360 * y ^ 4 - 395347128651 * y ^ 3 + 194174263012093 * y ^ 2 -
  34542690037985153 * y + 1163792125097648488

lemma steady_of_P373_zero {y : ℝ} (hy : 0 < y) (hden : 0 < den373 y) (hP : P373 y = 0) :
    IsPosSteadyState net373 rates373 (state373 y) := by
  have hden_ne : den373 y ≠ 0 := ne_of_gt hden
  have hx1_pos : 0 < x1_373 y := div_pos (by nlinarith [sq_nonneg y]) hden
  have hx3_pos : 0 < x3_373 y := div_pos (by linarith) (by norm_num)
  have hne : 85031973 - 118422 * y ≠ 0 := hden_ne
  have h1 : x1_373 y * den373 y = 12414428 + 39820 * y + 2255 * y ^ 2 := div_mul_cancel₀ _ hden_ne
  have h3 : x3_373 y * 17147 = 724 + 4959 * x1_373 y + 41 * y := div_mul_cancel₀ _ (by norm_num)
  constructor
  · intro i
    fin_cases i
    · simpa [state373] using hx1_pos
    · simpa [state373] using hy
    · simpa [state373] using hx3_pos
  · intro i
    fin_cases i
    · change massActionRHS net373 rates373 (state373 y) 0 = 0
      rw [rhs373_0]
      change 724 - 4959 * x1_373 y - 9 * x1_373 y * y + 55 * y * x3_373 y = 0
      apply mul_right_cancel₀ (mul_ne_zero hden_ne (by norm_num : (17147 : ℝ) ≠ 0))
      simp only [zero_mul]
      have hd : den373 y = 85031973 - 118422 * y := rfl
      linear_combination (-4959 * 17147 - 9 * 17147 * y + 55 * 4959 * y) * h1 +
        55 * y * den373 y * h3 + (724 * 17147 + 55 * 724 * y + 55 * 41 * y ^ 2) * hd
    · change massActionRHS net373 rates373 (state373 y) 1 = 0
      rw [rhs373_1]
      change 724 + 4959 * x1_373 y - 41 * y - 9 * x1_373 y * y + 50 * x1_373 y * x3_373 y = 0
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hden_ne) (by norm_num : (17147 : ℝ) ≠ 0))
      simp only [zero_mul]
      have hd : den373 y = 85031973 - 118422 * y := rfl
      have h1sq : (x1_373 y * den373 y) ^ 2 = (12414428 + 39820 * y + 2255 * y ^ 2) ^ 2 := by rw [h1]
      unfold P373 at hP
      linear_combination
        (4959 * 17147 - 9 * 17147 * y + 50 * 724 + 50 * 41 * y) * den373 y * h1 +
        50 * x1_373 y * den373 y ^ 2 * h3 +
        50 * 4959 * h1sq +
        ((724 - 41 * y) * 17147 * (den373 y + (85031973 - 118422 * y)) +
          (4959 * 17147 - 9 * 17147 * y + 50 * 724 + 50 * 41 * y) *
            (12414428 + 39820 * y + 2255 * y ^ 2)) * hd +
        154323 * hP
    · change massActionRHS net373 rates373 (state373 y) 2 = 0
      rw [rhs373_2]
      change 724 + 4959 * x1_373 y + 41 * y - 17147 * x3_373 y = 0
      linear_combination -h3

/-! ### Division-free rational interval bounds for Jacobian & Routh–Hurwitz certification -/

structure JacIvBox373 where
  a1 : QIv
  a2 : QIv
  det : QIv
  a3 : QIv
  rh : QIv

def mkJacBox373 (x1 y x3 : QIv) : JacIvBox373 :=
  let j00 : QIv := QIv.neg (QIv.add (QIv.const 4959) (QIv.mul (QIv.const 9) y))
  let j01 : QIv := QIv.sub (QIv.mul (QIv.const 55) x3) (QIv.mul (QIv.const 9) x1)
  let j02 : QIv := QIv.mul (QIv.const 55) y
  let j10 : QIv := QIv.add (QIv.sub (QIv.const 4959) (QIv.mul (QIv.const 9) y))
    (QIv.mul (QIv.const 50) x3)
  let j11 : QIv := QIv.neg (QIv.add (QIv.const 41) (QIv.mul (QIv.const 9) x1))
  let j12 : QIv := QIv.mul (QIv.const 50) x1
  let j20 : QIv := QIv.const 4959
  let j21 : QIv := QIv.const 41
  let j22 : QIv := QIv.const (-17147)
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

lemma jacBox373_sound {Ix1 Iy Ix3 : QIv} {y : ℝ}
    (hx1 : Ix1.mem (x1_373 y)) (hy : Iy.mem y) (hx3 : Ix3.mem (x3_373 y)) :
    let iv := mkJacBox373 Ix1 Iy Ix3
    let J := jacobian net373 rates373 (state373 y)
    iv.a1.mem (rhA1 J) ∧ iv.a3.mem (rhA3 J) ∧ iv.det.mem J.det ∧ iv.rh.mem (rhA1 J * rhA2 J - rhA3 J) := by
  dsimp only [mkJacBox373]
  rcases jac373_entries (state373 y) with ⟨hj00, hj01, hj02, hj10, hj11, hj12, hj20, hj21, hj22⟩
  change jacobian net373 rates373 (state373 y) 0 0 = -(4959 + 9 * y) at hj00
  change jacobian net373 rates373 (state373 y) 0 1 = 55 * x3_373 y - 9 * x1_373 y at hj01
  change jacobian net373 rates373 (state373 y) 0 2 = 55 * y at hj02
  change jacobian net373 rates373 (state373 y) 1 0 = 4959 - 9 * y + 50 * x3_373 y at hj10
  change jacobian net373 rates373 (state373 y) 1 1 = -(41 + 9 * x1_373 y) at hj11
  change jacobian net373 rates373 (state373 y) 1 2 = 50 * x1_373 y at hj12
  change jacobian net373 rates373 (state373 y) 2 0 = 4959 at hj20
  change jacobian net373 rates373 (state373 y) 2 1 = 41 at hj21
  change jacobian net373 rates373 (state373 y) 2 2 = -17147 at hj22
  have mj00 : (QIv.neg (QIv.add (QIv.const 4959) (QIv.mul (QIv.const 9) Iy))).mem
      (jacobian net373 rates373 (state373 y) 0 0) := by
    rw [hj00]; exact QIv.mem_neg (QIv.mem_add (by simpa using QIv.mem_const 4959)
      (QIv.mem_mul (by simpa using QIv.mem_const 9) hy))
  have mj01 : (QIv.sub (QIv.mul (QIv.const 55) Ix3) (QIv.mul (QIv.const 9) Ix1)).mem
      (jacobian net373 rates373 (state373 y) 0 1) := by
    rw [hj01]; exact QIv.mem_sub (QIv.mem_mul (by simpa using QIv.mem_const 55) hx3)
      (QIv.mem_mul (by simpa using QIv.mem_const 9) hx1)
  have mj02 : (QIv.mul (QIv.const 55) Iy).mem
      (jacobian net373 rates373 (state373 y) 0 2) := by
    rw [hj02]; exact QIv.mem_mul (by simpa using QIv.mem_const 55) hy
  have mj10 : (QIv.add (QIv.sub (QIv.const 4959) (QIv.mul (QIv.const 9) Iy)) (QIv.mul (QIv.const 50) Ix3)).mem
      (jacobian net373 rates373 (state373 y) 1 0) := by
    rw [hj10]; exact QIv.mem_add (QIv.mem_sub (by simpa using QIv.mem_const 4959)
      (QIv.mem_mul (by simpa using QIv.mem_const 9) hy))
      (QIv.mem_mul (by simpa using QIv.mem_const 50) hx3)
  have mj11 : (QIv.neg (QIv.add (QIv.const 41) (QIv.mul (QIv.const 9) Ix1))).mem
      (jacobian net373 rates373 (state373 y) 1 1) := by
    rw [hj11]; exact QIv.mem_neg (QIv.mem_add (by simpa using QIv.mem_const 41)
      (QIv.mem_mul (by simpa using QIv.mem_const 9) hx1))
  have mj12 : (QIv.mul (QIv.const 50) Ix1).mem
      (jacobian net373 rates373 (state373 y) 1 2) := by
    rw [hj12]; exact QIv.mem_mul (by simpa using QIv.mem_const 50) hx1
  have mj20 : (QIv.const 4959).mem (jacobian net373 rates373 (state373 y) 2 0) := by
    rw [hj20]; simpa using QIv.mem_const 4959
  have mj21 : (QIv.const 41).mem (jacobian net373 rates373 (state373 y) 2 1) := by
    rw [hj21]; simpa using QIv.mem_const 41
  have mj22 : (QIv.const (-17147)).mem (jacobian net373 rates373 (state373 y) 2 2) := by
    rw [hj22]; simpa using QIv.mem_const (-17147)
  have ma1 := QIv.mem_neg (QIv.mem_add (QIv.mem_add mj00 mj11) mj22)
  have mm01 := QIv.mem_sub (QIv.mem_mul mj00 mj11) (QIv.mem_mul mj01 mj10)
  have mm02 := QIv.mem_sub (QIv.mem_mul mj00 mj22) (QIv.mem_mul mj02 mj20)
  have mm12 := QIv.mem_sub (QIv.mem_mul mj11 mj22) (QIv.mem_mul mj12 mj21)
  have ma2 := QIv.mem_add (QIv.mem_add mm01 mm02) mm12
  have hdet_eq : (jacobian net373 rates373 (state373 y)).det =
      (jacobian net373 rates373 (state373 y) 0 0 *
        (jacobian net373 rates373 (state373 y) 1 1 * jacobian net373 rates373 (state373 y) 2 2 -
         jacobian net373 rates373 (state373 y) 1 2 * jacobian net373 rates373 (state373 y) 2 1) -
       jacobian net373 rates373 (state373 y) 0 1 *
        (jacobian net373 rates373 (state373 y) 1 0 * jacobian net373 rates373 (state373 y) 2 2 -
         jacobian net373 rates373 (state373 y) 1 2 * jacobian net373 rates373 (state373 y) 2 0)) +
      jacobian net373 rates373 (state373 y) 0 2 *
        (jacobian net373 rates373 (state373 y) 1 0 * jacobian net373 rates373 (state373 y) 2 1 -
         jacobian net373 rates373 (state373 y) 1 1 * jacobian net373 rates373 (state373 y) 2 0) := by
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

lemma exists_root_P373_of_sign_pos_neg {lo hi : ℚ} (hle : (lo : ℝ) ≤ (hi : ℝ))
    (hlo : 0 < P373 lo) (hhi : P373 hi < 0) :
    ∃ y : ℝ, (⟨lo, hi⟩ : QIv).mem y ∧ P373 y = 0 := by
  have hcont : Continuous P373 := by unfold P373; fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc (P373 hi) (P373 lo) := ⟨le_of_lt hhi, le_of_lt hlo⟩
  rcases intermediate_value_Icc' hle hcont.continuousOn h0 with ⟨y, hy, hPy⟩
  exact ⟨y, hy, hPy⟩

lemma exists_root_P373_of_sign_neg_pos {lo hi : ℚ} (hle : (lo : ℝ) ≤ (hi : ℝ))
    (hlo : P373 lo < 0) (hhi : 0 < P373 hi) :
    ∃ y : ℝ, (⟨lo, hi⟩ : QIv).mem y ∧ P373 y = 0 := by
  have hcont : Continuous P373 := by unfold P373; fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc (P373 lo) (P373 hi) := ⟨le_of_lt hlo, le_of_lt hhi⟩
  rcases intermediate_value_Icc hle hcont.continuousOn h0 with ⟨y, hy, hPy⟩
  exact ⟨y, hy, hPy⟩

lemma mem_div_of_mul_bounds {a b : ℚ} {N D : ℝ} (hD : 0 < D)
    (hlo : (a : ℝ) * D ≤ N) (hhi : N ≤ (b : ℝ) * D) :
    (⟨a, b⟩ : QIv).mem (N / D) :=
  ⟨(le_div_iff₀ hD).mpr hlo, (div_le_iff₀ hD).mpr hhi⟩

/-! ### Certification of all 4 steady states (2 exponentially stable + 2 unstable) -/

theorem exists_E1_stable :
    ∃ y : ℝ, (⟨43, 44⟩ : QIv).mem y ∧
      IsPosSteadyState net373 rates373 (state373 y) ∧
      IsNondegenerate net373 rates373 (state373 y) ∧
      IsExpStable net373 rates373 (state373 y) := by
  have ⟨y, hy, hP⟩ := exists_root_P373_of_sign_pos_neg (lo := 43) (hi := 44)
    (by norm_num) (by norm_num [P373]) (by norm_num [P373])
  have hyR : (43 : ℝ) ≤ y ∧ y ≤ 44 := by simpa [QIv.mem] using hy
  have hden : 0 < den373 y := by unfold den373; linarith
  have hss : IsPosSteadyState net373 rates373 (state373 y) :=
    steady_of_P373_zero (by linarith) hden hP
  have hx1 : (⟨11/50, 6/25⟩ : QIv).mem (x1_373 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den373; push_cast; nlinarith)
      (by unfold den373; push_cast; nlinarith)
  have hx1R : (11 / 50 : ℝ) ≤ x1_373 y ∧ x1_373 y ≤ 6 / 25 := by simpa [QIv.mem] using hx1
  have hx3 : (⟨1/5, 11/50⟩ : QIv).mem (x3_373 y) :=
    mem_div_of_mul_bounds (by norm_num)
      (by push_cast; linarith)
      (by push_cast; linarith)
  have hsound := jacBox373_sound hx1 hy hx3
  have ha1 : 0 < rhA1 (jacobian net373 rates373 (state373 y)) :=
    QIv.pos_of_lo_pos hsound.1 (by norm_num [mkJacBox373, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ha3 : 0 < rhA3 (jacobian net373 rates373 (state373 y)) :=
    QIv.pos_of_lo_pos hsound.2.1 (by norm_num [mkJacBox373, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have hrh : 0 < rhA1 (jacobian net373 rates373 (state373 y)) * rhA2 (jacobian net373 rates373 (state373 y)) -
      rhA3 (jacobian net373 rates373 (state373 y)) :=
    QIv.pos_of_lo_pos hsound.2.2.2 (by norm_num [mkJacBox373, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ⟨hnd, hst⟩ := isNondegenerate_and_expStable_of_jacobian (routh_hurwitz_stable _ ha1 ha3 hrh)
  exact ⟨y, hy, hss, hnd, hst⟩

theorem exists_E2_unstable :
    ∃ y : ℝ, (⟨355, 356⟩ : QIv).mem y ∧
      IsPosSteadyState net373 rates373 (state373 y) ∧
      IsNondegenerate net373 rates373 (state373 y) ∧
      IsUnstable net373 rates373 (state373 y) := by
  have ⟨y, hy, hP⟩ := exists_root_P373_of_sign_neg_pos (lo := 355) (hi := 356)
    (by norm_num) (by norm_num [P373]) (by norm_num [P373])
  have hyR : (355 : ℝ) ≤ y ∧ y ≤ 356 := by simpa [QIv.mem] using hy
  have hden : 0 < den373 y := by unfold den373; linarith
  have hss : IsPosSteadyState net373 rates373 (state373 y) :=
    steady_of_P373_zero (by linarith) hden hP
  have hx1 : (⟨361/50, 729/100⟩ : QIv).mem (x1_373 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den373; push_cast; nlinarith)
      (by unfold den373; push_cast; nlinarith)
  have hx1R : (361 / 50 : ℝ) ≤ x1_373 y ∧ x1_373 y ≤ 729 / 100 := by simpa [QIv.mem] using hx1
  have hx3 : (⟨297/100, 301/100⟩ : QIv).mem (x3_373 y) :=
    mem_div_of_mul_bounds (by norm_num)
      (by push_cast; linarith)
      (by push_cast; linarith)
  have hsound := jacBox373_sound hx1 hy hx3
  have hdet : 0 < (jacobian net373 rates373 (state373 y)).det :=
    QIv.pos_of_lo_pos hsound.2.2.1 (by norm_num [mkJacBox373, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ⟨hnd, hun⟩ := isNondegenerate_and_unstable_of_jacobian (unstable_of_det_pos _ hdet)
  exact ⟨y, hy, hss, hnd, hun⟩

theorem exists_E3_stable :
    ∃ y : ℝ, (⟨2484/5, 4969/10⟩ : QIv).mem y ∧
      IsPosSteadyState net373 rates373 (state373 y) ∧
      IsNondegenerate net373 rates373 (state373 y) ∧
      IsExpStable net373 rates373 (state373 y) := by
  have ⟨y, hy, hP⟩ := exists_root_P373_of_sign_pos_neg (lo := 2484/5) (hi := 4969/10)
    (by norm_num) (by norm_num [P373]) (by norm_num [P373])
  have hyR : (2484 / 5 : ℝ) ≤ y ∧ y ≤ 4969 / 10 := by simpa [QIv.mem] using hy
  have hden : 0 < den373 y := by unfold den373; linarith
  have hss : IsPosSteadyState net373 rates373 (state373 y) :=
    steady_of_P373_zero (by linarith) hden hP
  have hx1 : (⟨2247/100, 45/2⟩ : QIv).mem (x1_373 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den373; push_cast; nlinarith)
      (by unfold den373; push_cast; nlinarith)
  have hx1R : (2247 / 100 : ℝ) ≤ x1_373 y ∧ x1_373 y ≤ 45 / 2 := by simpa [QIv.mem] using hx1
  have hx3 : (⟨193/25, 387/50⟩ : QIv).mem (x3_373 y) :=
    mem_div_of_mul_bounds (by norm_num)
      (by push_cast; linarith)
      (by push_cast; linarith)
  have hsound := jacBox373_sound hx1 hy hx3
  have ha1 : 0 < rhA1 (jacobian net373 rates373 (state373 y)) :=
    QIv.pos_of_lo_pos hsound.1 (by norm_num [mkJacBox373, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ha3 : 0 < rhA3 (jacobian net373 rates373 (state373 y)) :=
    QIv.pos_of_lo_pos hsound.2.1 (by norm_num [mkJacBox373, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have hrh : 0 < rhA1 (jacobian net373 rates373 (state373 y)) * rhA2 (jacobian net373 rates373 (state373 y)) -
      rhA3 (jacobian net373 rates373 (state373 y)) :=
    QIv.pos_of_lo_pos hsound.2.2.2 (by norm_num [mkJacBox373, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ⟨hnd, hst⟩ := isNondegenerate_and_expStable_of_jacobian (routh_hurwitz_stable _ ha1 ha3 hrh)
  exact ⟨y, hy, hss, hnd, hst⟩

theorem exists_E4_unstable :
    ∃ y : ℝ, (⟨559, 560⟩ : QIv).mem y ∧
      IsPosSteadyState net373 rates373 (state373 y) ∧
      IsNondegenerate net373 rates373 (state373 y) ∧
      IsUnstable net373 rates373 (state373 y) := by
  have ⟨y, hy, hP⟩ := exists_root_P373_of_sign_neg_pos (lo := 559) (hi := 560)
    (by norm_num) (by norm_num [P373]) (by norm_num [P373])
  have hyR : (559 : ℝ) ≤ y ∧ y ≤ 560 := by simpa [QIv.mem] using hy
  have hden : 0 < den373 y := by unfold den373; linarith
  have hss : IsPosSteadyState net373 rates373 (state373 y) :=
    steady_of_P373_zero (by linarith) hden hP
  have hx1 : (⟨157/4, 991/25⟩ : QIv).mem (x1_373 y) :=
    mem_div_of_mul_bounds hden
      (by unfold den373; push_cast; nlinarith)
      (by unfold den373; push_cast; nlinarith)
  have hx1R : (157 / 4 : ℝ) ≤ x1_373 y ∧ x1_373 y ≤ 991 / 25 := by simpa [QIv.mem] using hx1
  have hx3 : (⟨1273/100, 257/20⟩ : QIv).mem (x3_373 y) :=
    mem_div_of_mul_bounds (by norm_num)
      (by push_cast; linarith)
      (by push_cast; linarith)
  have hsound := jacBox373_sound hx1 hy hx3
  have hdet : 0 < (jacobian net373 rates373 (state373 y)).det :=
    QIv.pos_of_lo_pos hsound.2.2.1 (by norm_num [mkJacBox373, QIv.const, QIv.neg, QIv.add, QIv.sub, QIv.mul])
  have ⟨hnd, hun⟩ := isNondegenerate_and_unstable_of_jacobian (unstable_of_det_pos _ hdet)
  exact ⟨y, hy, hss, hnd, hun⟩

/-- Converse elimination for `net373` at `rates373`: EVERY positive steady state `x` has
    `den373 (x 1) ≠ 0`, `x = state373 (x 1)`, and `P373 (x 1) = 0`. -/
lemma steady_state_elim_373 (x : Fin 3 → ℝ) (hss : IsPosSteadyState net373 rates373 x) :
    den373 (x 1) ≠ 0 ∧ x = state373 (x 1) ∧ P373 (x 1) = 0 := by
  have hx1 : 0 < x 1 := hss.1 1
  have hf1 : 724 - 4959 * x 0 - 9 * x 0 * x 1 + 55 * x 1 * x 2 = 0 := by
    have h := hss.2 0; rw [rhs373_0] at h; exact h
  have hf2 : 724 + 4959 * x 0 - 41 * x 1 - 9 * x 0 * x 1 + 50 * x 0 * x 2 = 0 := by
    have h := hss.2 1; rw [rhs373_1] at h; exact h
  have hf3 : 724 + 4959 * x 0 + 41 * x 1 - 17147 * x 2 = 0 := by
    have h := hss.2 2; rw [rhs373_2] at h; exact h
  have hx0_mul : den373 (x 1) * x 0 = 12414428 + 39820 * x 1 + 2255 * x 1 ^ 2 := by
    unfold den373
    linear_combination -17147 * hf1 - 55 * x 1 * hf3
  have hden_ne : den373 (x 1) ≠ 0 := by
    intro hden0
    have hrhs0 : 12414428 + 39820 * x 1 + 2255 * x 1 ^ 2 = 0 := by
      rw [← hx0_mul, hden0]; ring
    nlinarith [sq_nonneg (x 1)]
  have hx0_eq : x 0 = x1_373 (x 1) := by
    unfold x1_373
    rw [eq_div_iff hden_ne]
    linarith
  have hx2_eq : x 2 = x3_373 (x 1) := by
    unfold x3_373
    rw [← hx0_eq, eq_div_iff (by norm_num : (17147 : ℝ) ≠ 0)]
    linarith
  have hx_eq : x = state373 (x 1) := by
    funext i
    fin_cases i
    · exact hx0_eq
    · rfl
    · exact hx2_eq
  have hP : P373 (x 1) = 0 := by
    have h1sq : (den373 (x 1) * x 0) ^ 2 = (12414428 + 39820 * x 1 + 2255 * x 1 ^ 2) ^ 2 := by
      rw [hx0_mul]
    have h3 : 17147 * x 2 = 724 + 4959 * x 0 + 41 * x 1 := by linarith
    have h154 : 154323 * P373 (x 1) = 0 := by
      have hd : den373 (x 1) = 85031973 - 118422 * x 1 := rfl
      unfold P373
      linear_combination 17147 * den373 (x 1) ^ 2 * hf2 -
        (4959 * 17147 - 9 * 17147 * x 1 + 50 * 724 + 50 * 41 * x 1) * den373 (x 1) * hx0_mul -
        50 * x 0 * den373 (x 1) ^ 2 * h3 -
        50 * 4959 * h1sq -
        ((724 - 41 * x 1) * 17147 * (den373 (x 1) + (85031973 - 118422 * x 1)) +
          (4959 * 17147 - 9 * 17147 * x 1 + 50 * 724 + 50 * 41 * x 1) *
            (12414428 + 39820 * x 1 + 2255 * x 1 ^ 2)) * hd
    linarith
  exact ⟨hden_ne, hx_eq, hP⟩

/-- MAIN THEOREM 2 (Breaking the (3, 6, 3) ceiling of 3 at m = 7):
    There exists a full-dimensional (3, 7, 3) quadratic zero-one reaction network (with all 7
    distinct quadratic reactant complexes) and strictly positive integer rate constants admitting
    **exact** 4 pairwise-distinct nondegenerate positive steady states (completeness proved in Lean;
    2 exponentially stable + 2 unstable with respect to Mathlib's `fderiv`). -/
theorem main_four_states_373 :
    (stoichMatrix net373).rank = 3 ∧
    (∀ j : Fin 7, 0 < rates373 j) ∧
    ∃ E : Fin 4 → (Fin 3 → ℝ),
      (∀ a b : Fin 4, a < b → E a 1 < E b 1) ∧
      (∀ i : Fin 4, IsPosSteadyState net373 rates373 (E i)) ∧
      (∀ x : Fin 3 → ℝ, IsPosSteadyState net373 rates373 x → ∃ i : Fin 4, x = E i) ∧
      (∀ i : Fin 4, IsNondegenerate net373 rates373 (E i)) ∧
      IsExpStable net373 rates373 (E 0) ∧
      IsUnstable net373 rates373 (E 1) ∧
      IsExpStable net373 rates373 (E 2) ∧
      IsUnstable net373 rates373 (E 3) := by
  rcases exists_E1_stable with ⟨y1, hy1, hss1, hnd1, hst1⟩
  rcases exists_E2_unstable with ⟨y2, hy2, hss2, hnd2, hun2⟩
  rcases exists_E3_stable with ⟨y3, hy3, hss3, hnd3, hst3⟩
  rcases exists_E4_unstable with ⟨y4, hy4, hss4, hnd4, hun4⟩
  have h12 : y1 < y2 := by
    have a := hy1.2; have b := hy2.1; norm_num at a b; linarith
  have h23 : y2 < y3 := by
    have a := hy2.2; have b := hy3.1; norm_num at a b; linarith
  have h34 : y3 < y4 := by
    have a := hy3.2; have b := hy4.1; norm_num at a b; linarith
  let E : Fin 4 → (Fin 3 → ℝ)
    | 0 => state373 y1
    | 1 => state373 y2
    | 2 => state373 y3
    | 3 => state373 y4
  refine ⟨stoichMatrix_net373_rank, rates373_pos, E, ?_, ?_, ?_, ?_, hst1, hun2, hst3, hun4⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | (dsimp only [E, state373]; linarith)
  · intro i
    fin_cases i
    · exact hss1
    · exact hss2
    · exact hss3
    · exact hss4
  · intro x hssx
    have ⟨_, hxeq, hPx⟩ := steady_state_elim_373 x hssx
    have hP1 : P373 y1 = 0 := (steady_state_elim_373 (state373 y1) hss1).2.2
    have hP2 : P373 y2 = 0 := (steady_state_elim_373 (state373 y2) hss2).2.2
    have hP3 : P373 y3 = 0 := (steady_state_elim_373 (state373 y3) hss3).2.2
    have hP4 : P373 y4 = 0 := (steady_state_elim_373 (state373 y4) hss4).2.2
    have hmem := quartic_four_roots_exhaust
      (a4 := 271664360) (a3 := -395347128651) (a2 := 194174263012093)
      (a1 := -34542690037985153) (a0 := 1163792125097648488)
      (r1 := y1) (r2 := y2) (r3 := y3) (r4 := y4) (y := x 1)
      (by norm_num)
      (ne_of_lt h12) (ne_of_lt (by linarith)) (ne_of_lt (by linarith))
      (ne_of_lt h23) (ne_of_lt (by linarith)) (ne_of_lt h34)
      (by unfold P373 at hP1; linarith)
      (by unfold P373 at hP2; linarith)
      (by unfold P373 at hP3; linarith)
      (by unfold P373 at hP4; linarith)
      (by unfold P373 at hPx; linarith)
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨0, hxeq⟩
    · exact ⟨1, hxeq⟩
    · exact ⟨2, hxeq⟩
    · exact ⟨3, hxeq⟩
  · intro i
    fin_cases i
    · exact hnd1
    · exact hnd2
    · exact hnd3
    · exact hnd4

end CRNT.FourStates373
