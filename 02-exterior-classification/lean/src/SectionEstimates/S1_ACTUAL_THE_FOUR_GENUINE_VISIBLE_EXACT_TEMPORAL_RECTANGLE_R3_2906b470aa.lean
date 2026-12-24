import TOD4_TOD5_S1_ACTUAL_EVERY_RETAINED_LABEL_HAS_ITS_OWN_EXACT_ONE_OF_FOUR_VISIBLE_NATIVE_PRODUCT_FORMS_R3

open Set Filter Function Topology Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- A height can be a real horizon height, or the artificial
bound of a *smaller* working product. This rectangle never claims
anything about physical membership on the larger product. -/
structure ActualS1ExactVisibleNativeRectangle
    (D U : Set (SpaceModel×ℝ)) (p : SpaceModel) (a : ℝ) where
  r : ℝ
  ρ : ℝ
  r_pos : 0<r
  ρ_pos : 0<ρ
  lo : SpaceModel → ℝ
  hi : SpaceModel → ℝ
  lowerFace : Bool
  upperFace : Bool
  buffer : ball p r×ˢIoo (a-ρ) (a+ρ)⊆U
  lo_smooth : ContDiffOn ℝ ∞ lo (ball p r)
  hi_smooth : ContDiffOn ℝ ∞ hi (ball p r)
  lower : if lowerFace then lo p = a else lo = (fun _ => a - ρ)
  upper : if upperFace then hi p = a else hi = (fun _ => a + ρ)
  low_mem : ∀ y∈ball p r,lo y∈Icc (a-ρ) (a+ρ)
  high_mem : ∀ y∈ball p r,hi y∈Icc (a-ρ) (a+ρ)
  exact_side : ∀ y∈ball p r,∀ t∈Ioo (a-ρ) (a+ρ),(y,t)∈D↔lo y<t∧t<hi y
  natural : (∀ y∈ball p r,lo y<hi y) ∨
    (lowerFace=true ∧ upperFace=true ∧
      ∀ y∈ball p r,lo y∈Ioo (a-ρ) (a+ρ)∧hi y∈Ioo (a-ρ) (a+ρ)∧
        fderiv ℝ (hi - lo) y ≠ 0)

set_option maxHeartbeats 1900000 in
theorem actualS1_four_shape_optional_faces_cut_out_an_exact_rectangle_in_any_original_buffer
    (D U : Set (SpaceModel×ℝ)) (p : SpaceModel) (a : ℝ)
    (U₀ : U∈𝓝 (p,a)) (L R : SpaceModel→ℝ) (lf rf : Bool)
    (L₀ : L p=a) (R₀ : R p=a)
    (LS : ∀ᶠ y in 𝓝 p,ContDiffAt ℝ ∞ L y)
    (RS : ∀ᶠ y in 𝓝 p,ContDiffAt ℝ ∞ R y)
    (gap : ∀ᶠ y in 𝓝 p,lf = true → rf = true → fderiv ℝ (R - L) y ≠ 0)
    (exact₀ : ∀ᶠ q in 𝓝 (p,a),q∈D↔(lf = true → L q.1 < q.2)∧(rf = true → q.2 < R q.1)) :
    Nonempty (ActualS1ExactVisibleNativeRectangle D U p a) := by
  obtain ⟨d,d₀,dB⟩ := Metric.mem_nhds_iff.mp
    (show {q | q∈U∧(q∈D↔(lf = true → L q.1 < q.2)∧(rf = true → q.2 < R q.1))}∈𝓝 (p,a)
      from (show ∀ᶠ q in 𝓝 (p,a),q∈U from U₀).and exact₀)
  let ρ := d/2
  let I := Ioo (a-ρ) (a+ρ)
  have ρ₀ : 0<ρ := half_pos d₀
  have aI : a∈I := ⟨by linarith only [ρ₀],by linarith only [ρ₀]⟩
  have LL : ∀ᶠ y in 𝓝 p,L y∈I := by
    apply LS.self_of_nhds.continuousAt.tendsto.eventually
    rw [L₀]
    exact isOpen_Ioo.mem_nhds aI
  have RR : ∀ᶠ y in 𝓝 p,R y∈I := by
    apply RS.self_of_nhds.continuousAt.tendsto.eventually
    rw [R₀]
    exact isOpen_Ioo.mem_nhds aI
  obtain ⟨s,s₀,sB⟩ := Metric.mem_nhds_iff.mp (LL.and (RR.and (LS.and (RS.and gap))))
  let r := min d s
  have r₀ : 0<r := lt_min d₀ s₀
  have data (y : SpaceModel) (Y : y∈ball p r) :
      L y∈I∧R y∈I∧ContDiffAt ℝ ∞ L y∧ContDiffAt ℝ ∞ R y∧
        (lf = true → rf = true → fderiv ℝ (R - L) y ≠ 0) := sB (ball_subset_ball (min_le_right _ _) Y)
  have pack (y : SpaceModel) (Y : y∈ball p r) (t : ℝ) (T : t∈I) :
      (y,t)∈U∧((y,t)∈D↔(lf = true → L y < t)∧(rf = true → t < R y)) := by
    apply dB
    change max (dist y p) (dist t a)<d
    refine max_lt_iff.mpr ⟨Y.trans_le (min_le_left _ _),?_⟩
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith only [T.1,d₀,show ρ=d/2 from rfl],by linarith only [T.2,d₀,show ρ=d/2 from rfl]⟩
  let l := if lf then L else fun _=>a-ρ
  let h := if rf then R else fun _=>a+ρ
  have lS : ContDiffOn ℝ ∞ l (ball p r) := by
    cases lf
    · simpa [l] using (contDiff_const (c:=a-ρ)).contDiffOn
    · simpa [l] using (show ContDiffOn ℝ ∞ L (ball p r) from
        fun y Y=>(data y Y).2.2.1.contDiffWithinAt)
  have hS : ContDiffOn ℝ ∞ h (ball p r) := by
    cases rf
    · simpa [h] using (contDiff_const (c:=a+ρ)).contDiffOn
    · simpa [h] using (show ContDiffOn ℝ ∞ R (ball p r) from
        fun y Y=>(data y Y).2.2.2.1.contDiffWithinAt)
  have aB : a-ρ≤a+ρ := by linarith only [ρ₀]
  refine ⟨⟨r,ρ,r₀,ρ₀,l,h,lf,rf,fun q Q=>(pack q.1 Q.1 q.2 Q.2).1,lS,hS,?_,?_,?_,?_,?_,?_⟩⟩
  · cases lf <;> simp [l,L₀]
  · cases rf <;> simp [h,R₀]
  · intro y Y
    cases lf
    · exact ⟨le_rfl,aB⟩
    · exact Ioo_subset_Icc_self (data y Y).1
  · intro y Y
    cases rf
    · exact ⟨aB,le_rfl⟩
    · exact Ioo_subset_Icc_self (data y Y).2.1
  · intro y Y t T
    apply (pack y Y t T).2.trans
    have A : (lf = true → L y < t)↔l y<t := by cases lf <;> simp [l,T.1]
    have B : (rf = true → t < R y)↔t<h y := by cases rf <;> simp [h,T.2]
    exact and_congr A B
  · cases lf <;> cases rf
    · exact Or.inl (fun _ _=>by change a-ρ<a+ρ; linarith only [ρ₀])
    · exact Or.inl (fun y Y=>(data y Y).2.1.1)
    · exact Or.inl (fun y Y=>(data y Y).1.2)
    · exact Or.inr ⟨rfl,rfl,fun y Y=>⟨(data y Y).1,(data y Y).2.1,(data y Y).2.2.2.2 rfl rfl⟩⟩

/-- Push the four unbounded germs into a small actual product whose
full rectangle is already inside the specified larger source room.
Only the branch with two real faces has a closed one-sided screen. -/
theorem ActualS1ExactVisibleNativeProductForm.small_exact_native_rectangle
    {D : Set (SpaceModel×ℝ)} {p : SpaceModel} {a : ℝ}
    (G : ActualS1ExactVisibleNativeProductForm D p a)
    (U : Set (SpaceModel×ℝ)) (U₀ : U∈𝓝 (p,a)) :
    Nonempty (ActualS1ExactVisibleNativeRectangle D U p a) := by
  let C : SpaceModel→ℝ := fun _=>a
  have CS : ∀ᶠ y in 𝓝 p,ContDiffAt ℝ ∞ C y := Eventually.of_forall fun _=>contDiffAt_const
  cases G with
  | interior R =>
    apply actualS1_four_shape_optional_faces_cut_out_an_exact_rectangle_in_any_original_buffer
      D U p a U₀ C C false false rfl rfl CS CS
    · exact Eventually.of_forall (fun _ B=>by cases B)
    · exact R.mono (fun _ X=>by simp [X])
  | future h h₀ hs R =>
    apply actualS1_four_shape_optional_faces_cut_out_an_exact_rectangle_in_any_original_buffer
      D U p a U₀ C h false true rfl h₀ CS hs
    · exact Eventually.of_forall (fun _ B=>by cases B)
    · simpa using R
  | past h h₀ hs R =>
    apply actualS1_four_shape_optional_faces_cut_out_an_exact_rectangle_in_any_original_buffer
      D U p a U₀ h C true false h₀ rfl hs CS
    · exact Eventually.of_forall (fun _ _ B=>by cases B)
    · simpa using R
  | corner lo hi l₀ h₀ ls hs gap R =>
    apply actualS1_four_shape_optional_faces_cut_out_an_exact_rectangle_in_any_original_buffer
      D U p a U₀ lo hi true true l₀ h₀ ls hs
    · exact gap.mono (fun _ X _ _=>X)
    · simpa using R

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_four_shape_optional_faces_cut_out_an_exact_rectangle_in_any_original_buffer
#print axioms EMClassification.Tod4.ActualS1ExactVisibleNativeProductForm.small_exact_native_rectangle

