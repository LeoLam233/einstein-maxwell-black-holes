import C30RSeatSpin.OriginalPhysicalTheSameActualProjectiveHorizonModelHasUniformSmoothZeroFirstAndSecondNormalizationJetsOnItsOneCompactCoefficientBodyR6
import C30RSeatSpin.OriginalPhysicalTheSameTrueScaledAmbientMaxwellKomarAndStationaryRowsPayBothFinalHorizontalFluxFormsAndShiftR4

/-! Only one actual physical input supplies the late Ernst coefficients:
use the original stationary norm and the same three ADM-gauged real
potentials on the rescaled physical event. Time normalization multiplies
the two electromagnetic potentials by a⁻¹ and the twist by a⁻².
The real-part and denominator margins then hold on the whole annulus,
without selecting another potential or requiring the final graph. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic ChartCovariance StationaryRicci Recovery
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel

private theorem original_ernst_complex_norm_pair (a b : ℝ) : ‖Complex.mk a b‖≤|a|+|b| := by
  have e : Complex.mk a b=(a:ℂ)+(b:ℂ)*Complex.I := by apply Complex.ext <;> simp
  rw [e]
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] using
    norm_add_le (a:ℂ) ((b:ℂ)*Complex.I)

private def scaledTrueErnstTuple (f a b c : ℝ) : ℂ :=
  Complex.mk ((1-f+a^2+b^2)/2) (-c/2)

private theorem true_ernst_polynomial_difference
    (f a b c f₀ a₀ b₀ c₀ B L : ℝ) (Bpos : 0≤B)
    (ar : |a| ≤B) (br : |b| ≤B) (at₀ : |a₀| ≤B) (bt₀ : |b₀| ≤B)
    (df : |f-f₀| ≤L) (da : |a-a₀| ≤L) (db : |b-b₀| ≤L) (dc : |c-c₀| ≤L) :
    ‖scaledTrueErnstTuple f a b c-scaledTrueErnstTuple f₀ a₀ b₀ c₀‖≤(1+2*B)*L := by
  have sqdiff {x y : ℝ} (xr : |x| ≤B) (yr : |y| ≤B) (d : |x-y| ≤L) :
      |x^2-y^2| ≤L*(2*B) := by
    rw [show x^2-y^2=(x-y)*(x+y) by ring,abs_mul]
    exact mul_le_mul d ((abs_add_le _ _).trans ((add_le_add xr yr).trans_eq (by ring))) (abs_nonneg _) ((abs_nonneg _).trans d)
  have ra := sqdiff ar at₀ da
  have rb := sqdiff br bt₀ db
  let d := -(f-f₀)+(a^2-a₀^2)+(b^2-b₀^2)
  have R : scaledTrueErnstTuple f a b c-scaledTrueErnstTuple f₀ a₀ b₀ c₀ =
      Complex.mk (d/2) (-(c-c₀)/2) := by
    apply Complex.ext
    · change (1-f+a^2+b^2)/2 - (1-f₀+a₀^2+b₀^2)/2=d/2
      dsimp [d]; ring
    · change -c/2 - -c₀/2=-(c-c₀)/2
      ring
  have D : |d| ≤L+L*(2*B)+L*(2*B) := by
    unfold d
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (by rwa [abs_neg]) ra)) rb)
  rw [R]
  refine (original_ernst_complex_norm_pair _ _).trans ?_
  rw [abs_div,abs_div,abs_neg,show |(2:ℝ)|=2 by norm_num]
  have ed := add_le_add (div_le_div_of_nonneg_right D (by norm_num : 0≤(2:ℝ)))
    (div_le_div_of_nonneg_right dc (by norm_num : 0≤(2:ℝ)))
  exact ed.trans_eq (by ring)

private theorem true_ernst_polynomial_value
    (f a b c B : ℝ) (B₀ : 0≤B) (F : |f| ≤B) (A : |a| ≤B) (D : |b| ≤B) (C : |c| ≤B) :
    ‖scaledTrueErnstTuple f a b c‖≤1+B+B^2 := by
  have a₂ : a^2≤B^2 := (sq_le_sq).2 (by rwa [abs_of_nonneg B₀])
  have b₂ : b^2≤B^2 := (sq_le_sq).2 (by rwa [abs_of_nonneg B₀])
  have R : |1-f+a^2+b^2| ≤1+B+B^2+B^2 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (abs_sub _ _).trans (by simpa only [abs_one] using add_le_add_right F (1:ℝ))
      · rwa [abs_of_nonneg (sq_nonneg _)]
    · rwa [abs_of_nonneg (sq_nonneg _)]
  unfold scaledTrueErnstTuple
  refine (original_ernst_complex_norm_pair _ _).trans ?_
  rw [abs_div,abs_div,abs_neg,show |(2:ℝ)|=2 by norm_num]
  exact (add_le_add (div_le_div_of_nonneg_right R (by norm_num : 0≤(2:ℝ)))
    (div_le_div_of_nonneg_right C (by norm_num : 0≤(2:ℝ)))).trans (by linarith)

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem original_marked_Ernst_tuple_on_one_actual_event (D : RestActualOriginalPhysicalEndReceipt H τ) (x : M) :
    (1-knActualRawPhysicalMarkedErnst H D x)/2 =
      scaledTrueErnstTuple (-(D.a⁻¹^2*H.g x (H.T x) (H.T x)))
        (D.a⁻¹*D.electric x) (D.a⁻¹*D.magnetic x) (D.a⁻¹^2*D.twist x) := by
  have rawPoint (r c : ℝ) : (r:ℂ)+Complex.I*(c:ℂ)=Complex.mk r c := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  unfold knActualRawPhysicalMarkedErnst
  rw [rawPoint]
  apply (div_eq_iff (by norm_num : (2:ℂ)≠0)).2
  apply Complex.ext <;> norm_num [scaledTrueErnstTuple, Complex.mul_re, Complex.mul_im] <;> ring

theorem the_actual_same_scaled_Einstein_Maxwell_stationary_norm_and_its_three_original_ADM_potentials_approach_one_Ernst_limit_and_enter_its_true_compact_projective_body
    (D : RestActualOriginalPhysicalEndReceipt H τ) (W : Set X) (write : ℝ→X→M)
    (fH eH bH cH : X→ℝ) (B C δ : ℝ) (B₀ : 0≤B) (C₀ : 0≤C) (δ₀ : 0<δ) :
    let α := D.a⁻¹
    let x := write
    let f := fun ε y=> -(α^2*H.g (x ε y) (H.T (x ε y)) (H.T (x ε y)))
    let U := fun ε y=>(1-knActualRawPhysicalMarkedErnst H D (x ε y))/2
    let UH := fun y=>scaledTrueErnstTuple (fH y) (α*eH y) (α*bH y) (α^2*cH y)
    (∀y∈W,fH y≤0 ∧ |fH y| ≤B ∧ |eH y| ≤B ∧ |bH y| ≤B ∧ |cH y| ≤B) →
    (∀ε∈Ioo (0:ℝ) δ,∀y∈W,|f ε y-fH y| ≤C*ε ∧
      |D.electric (x ε y)-eH y| ≤C*ε ∧ |D.magnetic (x ε y)-bH y| ≤C*ε ∧
      |D.twist (x ε y)-cH y| ≤C*ε) →
    ∃ A K L η : ℝ,0≤A ∧ 0≤K ∧ 0≤L ∧ 0<η ∧ η≤δ ∧
      ∀ε∈Ioo (0:ℝ) η,∀y∈W,‖U ε y-UH y‖≤L*ε ∧
      ‖knActualOriginalCoulombPotentialAt H D (x ε y)‖≤K ∧
      (1:ℝ)/2≤1+H.g (x ε y) (α • H.T (x ε y)) (α • H.T (x ε y)) ∧
      ∀s∈Icc (0:ℝ) 1, (s,f ε y,U ε y)∈nativeOriginalNearHorizonCompactBody A K := by
  intro α x f U UH init near
  let N := max 1 (max |α| (α^2))
  let A := (B+C)*N
  let K := max (1+A+A^2) (2*A)
  let P := C*N
  let L := (1+2*A)*P
  let η := min δ (min 1 (1/(2*(C+1))))
  have n1 : 1≤N := le_max_left _ _
  have np : 0≤N := zero_le_one.trans n1
  have an : |α| ≤N := (le_max_left _ _).trans (le_max_right _ _)
  have an₂ : |α^2| ≤N := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have Ap : 0≤A := by unfold A; positivity
  have Kp : 0≤K := (show 0≤2*A by positivity).trans (le_max_right _ _)
  have Pp : 0≤P := by unfold P; positivity
  have Lp : 0≤L := by unfold L; positivity
  have η₀ : 0<η := lt_min δ₀ (lt_min zero_lt_one (by positivity))
  refine ⟨A,K,L,η,Ap,Kp,Lp,η₀,min_le_left _ _,?_⟩
  intro ε he y hy
  obtain ⟨fs,fb,eb,bb,cb⟩ := init y hy
  have heδ : ε∈Ioo (0:ℝ) δ := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have hε : ε≤1 := he.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨df,de,db,dc⟩ := near ε heδ y hy
  have hP : C*ε≤P*ε := mul_le_mul_of_nonneg_right
    (by unfold P; exact le_mul_of_one_le_right C₀ n1) he.1.le
  have hsmall : C*ε≤1/2 := by
    have hi : ε≤1/(2*(C+1)) := he.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hm := (le_div_iff₀ (by positivity : 0<2*(C+1))).1 hi
    nlinarith only [hm,he.1.le]
  have scalar {a u v : ℝ} (aN : |a| ≤N) (d : |u-v| ≤C*ε) : |a*u-a*v| ≤P*ε := by
    rw [←mul_sub,abs_mul]
    exact (mul_le_mul aN d (abs_nonneg _) np).trans_eq (by unfold P;ring)
  have t_bound {u v : ℝ} (vB : |v| ≤B) (uv : |u-v| ≤C*ε) : |u| ≤B+C := by
    calc
      _=|(u-v)+v| := by rw [sub_add_cancel]
      _≤|u-v|+|v| := abs_add_le _ _
      _≤C*ε+B := add_le_add uv vB
      _≤_ := by nlinarith only [mul_le_mul_of_nonneg_left hε C₀]
  have bnd {a u : ℝ} (aN : |a| ≤N) (uB : |u| ≤B+C) : |a*u| ≤A := by
    rw [abs_mul]
    exact (mul_le_mul aN uB (abs_nonneg _) np).trans_eq (by unfold A;ring)
  have bnd₀ {a u : ℝ} (aN : |a| ≤N) (uB : |u| ≤B) : |a*u| ≤A :=
    bnd aN (uB.trans (le_add_of_nonneg_right C₀))
  have fB := t_bound fb df
  have Af : B+C≤A := by unfold A;exact le_mul_of_one_le_right (by positivity) n1
  have aA := bnd an (t_bound eb de)
  have bA := bnd an (t_bound bb db)
  have cA := bnd an₂ (t_bound cb dc)
  have u₀ : U ε y=scaledTrueErnstTuple (f ε y) (α*D.electric (x ε y))
      (α*D.magnetic (x ε y)) (α^2*D.twist (x ε y)) :=
    original_marked_Ernst_tuple_on_one_actual_event D (x ε y)
  have UE : ‖U ε y-UH y‖≤L*ε := by
    rw [u₀]
    exact (true_ernst_polynomial_difference _ _ _ _ _ _ _ _ A (P*ε) Ap
      aA bA (bnd₀ an eb) (bnd₀ an bb) (df.trans hP) (scalar an de) (scalar an db) (scalar an₂ dc)).trans_eq (by unfold L;ring)
  have UB : ‖U ε y‖≤K := by
    rw [u₀]
    exact (true_ernst_polynomial_value _ _ _ _ A Ap (fB.trans Af) aA bA cA).trans (le_max_left _ _)
  have φB : ‖knActualOriginalCoulombPotentialAt H D (x ε y)‖≤K := by
    change ‖Complex.mk (α*D.electric (x ε y)) (α*D.magnetic (x ε y))‖≤_
    exact ((original_ernst_complex_norm_pair _ _).trans ((add_le_add aA bA).trans_eq (by ring))).trans (le_max_right _ _)
  have fl : -A≤f ε y := (abs_le.mp (fB.trans Af)).1
  have fu : f ε y≤1/2 := by
    have h := (le_abs_self (f ε y-fH y)).trans (df.trans hsmall)
    linarith only [h,fs]
  have Ur : (1:ℝ)/4≤(U ε y).re := by
    rw [u₀]
    change (1:ℝ)/4≤(1-f ε y+(α*D.electric (x ε y))^2+(α*D.magnetic (x ε y))^2)/2
    linarith only [fu,sq_nonneg (α*D.electric (x ε y)),sq_nonneg (α*D.magnetic (x ε y))]
  have gT : H.g (x ε y) (α • H.T (x ε y)) (α • H.T (x ε y))=-(f ε y) := by
    rw [(H.g (x ε y) (α • H.T (x ε y))).map_smul,(H.g (x ε y)).map_smul]
    change α*(α*H.g (x ε y) (H.T (x ε y)) (H.T (x ε y)))=
      -(-(α^2*H.g (x ε y) (H.T (x ε y)) (H.T (x ε y))))
    ring
  refine ⟨UE,φB,?_ ,fun s hs=>⟨hs,⟨fl,fu⟩,UB,Ur⟩⟩
  rw [gT];linarith only [fu]

#print axioms the_actual_same_scaled_Einstein_Maxwell_stationary_norm_and_its_three_original_ADM_potentials_approach_one_Ernst_limit_and_enter_its_true_compact_projective_body

end
end EMClassification.Tod3.C30RSeatFlux
