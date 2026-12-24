import C30RSeatSpin.OriginalPhysicalTheSameRoundAngularCellBoundaryHasItsNativeRealLocalOpenChartR2
import C30RSeatSpin.OriginalPhysicalTwoTrueClosedAngularDisksWithTheirSameRimRecognizeTheSameCarrierAsTheTopologicalSphereR5
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! Real order on an actual punctured round rim. A closed interval
homeomorphism extends exactly by its signed affine tails; the current
physical missing point is then restored by one-point compactification,
not by differentiating the marked circle. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology OnePoint Submodule Module
open scoped Topology Pointwise InnerProductSpace
noncomputable section
set_option autoImplicit false

private def actualClosedIntervalClip (a b : ℝ) (ab : a≤b) (x : ℝ) : Icc a b :=
  ⟨max a (min b x),le_max_left _ _,max_le ab (min_le_left _ _)⟩

private theorem actual_closed_interval_clip_inside (a b : ℝ) (ab : a≤b) (x : Icc a b) :
    actualClosedIntervalClip a b ab x.val=x := by
  apply Subtype.ext
  change max a (min b x.val)=x.val
  rw [min_eq_right x.property.2,max_eq_right x.property.1]

private theorem actual_closed_interval_clip_residual (a b : ℝ) (ab : a≤b) (x : ℝ) :
    x-(actualClosedIntervalClip a b ab x).val=min (x-a) 0+max (x-b) 0 := by
  change x-max a (min b x)=min (x-a) 0+max (x-b) 0
  by_cases h : x≤a
  · rw [min_eq_right (h.trans ab),max_eq_left h,min_eq_left (sub_nonpos.mpr h),
      max_eq_right (sub_nonpos.mpr (h.trans ab)),add_zero]
  · by_cases k : b≤x
    · rw [min_eq_left k,max_eq_right ab,min_eq_right (sub_nonneg.mpr (ab.trans k)),
        max_eq_left (sub_nonneg.mpr k),zero_add]
    · have lo := le_of_lt (lt_of_not_ge h)
      have hi := le_of_lt (lt_of_not_ge k)
      rw [min_eq_right hi,max_eq_right lo,min_eq_right (sub_nonneg.mpr lo),max_eq_right (sub_nonpos.mpr hi)]
      ring

private theorem native_interval_monotone_identification_has_an_exact_whole_real_line_extension
    (a b : ℝ) (ab : a≤b) (g : Icc a b→ℝ) (gc : Continuous g) (gm : StrictMono g) :
    ∃ e : ℝ≃ₜℝ,∀ x : Icc a b,e x.val=g x := by
  let clip := actualClosedIntervalClip a b ab
  let tail (x : ℝ) := x-(clip x).val
  let h (x : ℝ) := g (clip x)+tail x
  have cc : Continuous clip :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hc : Continuous h := (gc.comp cc).add (continuous_id.sub (continuous_subtype_val.comp cc))
  have cm : Monotone clip := by
    intro x y xy
    change max a (min b x)≤max a (min b y)
    exact max_le_max_left _ (min_le_min_left _ xy)
  have tm : Monotone tail := by
    intro x y xy
    change x-(actualClosedIntervalClip a b ab x).val≤y-(actualClosedIntervalClip a b ab y).val
    rw [actual_closed_interval_clip_residual,actual_closed_interval_clip_residual]
    exact add_le_add (min_le_min_right _ (sub_le_sub_right xy a))
      (max_le_max_right _ (sub_le_sub_right xy b))
  have hm : StrictMono h := by
    intro x y xy
    rcases (cm xy.le).lt_or_eq with z|z
    · exact add_lt_add_of_lt_of_le (gm z) (tm xy.le)
    · have tv : tail x<tail y := by
        change x-(clip x).val<y-(clip y).val
        rw [z]
        exact sub_lt_sub_right xy _
      change g (clip x)+tail x<g (clip y)+tail y
      rw [z]
      exact add_lt_add_of_le_of_lt le_rfl tv
  have onto : Surjective h := by
    intro d
    let a₀ : Icc a b := ⟨a,le_rfl,ab⟩
    let b₀ : Icc a b := ⟨b,ab,le_rfl⟩
    let p := min a (a+d-g a₀)
    let q := max b (b+d-g b₀)
    have pA : p≤a := min_le_left _ _
    have qB : b≤q := le_max_left _ _
    have cp : clip p=a₀ := by
      apply Subtype.ext
      change max a (min b p)=a
      rw [min_eq_right (pA.trans ab),max_eq_left pA]
    have cq : clip q=b₀ := by
      apply Subtype.ext
      change max a (min b q)=b
      rw [min_eq_left qB,max_eq_right ab]
    have hp : h p≤d := by
      change g (clip p)+(p-(clip p).val)≤d
      rw [cp]
      have minp : p≤a+d-g a₀ := min_le_right _ _
      change g a₀+(p-a)≤d
      linarith only [minp]
    have hq : d≤h q := by
      change d≤g (clip q)+(q-(clip q).val)
      rw [cq]
      have maxq : b+d-g b₀≤q := le_max_right _ _
      change d≤g b₀+(q-b)
      linarith only [maxq]
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (pA.trans (ab.trans qB)) hc.continuousOn
      (show d∈Icc (h p) (h q) from ⟨hp,hq⟩)
    exact ⟨x,hx⟩
  let E : ℝ≃o ℝ := StrictMono.orderIsoOfSurjective h hm onto
  refine ⟨E.toHomeomorph,?_⟩
  intro x
  change h x.val=g x
  change g (clip x.val)+(x.val-(clip x.val).val)=g x
  rw [show clip x.val=x from actual_closed_interval_clip_inside a b ab x,sub_self,add_zero]

theorem any_actual_closed_real_interval_homeomorphism_extends_to_the_whole_real_line_with_its_values_unchanged
    {a b c d : ℝ} (ab : a≤b) (u : Icc a b≃ₜ Icc c d) :
    ∃ h : ℝ≃ₜℝ,∀ t : Icc a b,h t.val=(u t).val := by
  let h₀ (s : Icc a b) := (u s).val
  have hc : Continuous h₀ := continuous_subtype_val.comp u.continuous
  let g (s : ℝ) := h₀ (actualClosedIntervalClip a b ab s)
  have gc : Continuous g := hc.comp
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)
  have gi : InjOn g (Icc a b) := by
    intro x xx y yy equal
    have eq : (u (actualClosedIntervalClip a b ab x)).val=(u (actualClosedIntervalClip a b ab y)).val := equal
    have h := u.injective (Subtype.ext eq)
    rw [actual_closed_interval_clip_inside a b ab ⟨x,xx⟩,
      actual_closed_interval_clip_inside a b ab ⟨y,yy⟩] at h
    exact congrArg Subtype.val h
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' ab gc.continuousOn gi with inc|dec
  · have sh : StrictMono h₀ := by
      intro s t st
      have z := inc s.property t.property st
      change h₀ (actualClosedIntervalClip a b ab s.val)<
        h₀ (actualClosedIntervalClip a b ab t.val) at z
      rwa [actual_closed_interval_clip_inside,actual_closed_interval_clip_inside] at z
    exact native_interval_monotone_identification_has_an_exact_whole_real_line_extension a b ab h₀ hc sh
  · have sh : StrictMono (fun t=>-h₀ t) := by
      intro s t st
      have z := dec s.property t.property st
      change h₀ (actualClosedIntervalClip a b ab t.val)<
        h₀ (actualClosedIntervalClip a b ab s.val) at z
      rw [actual_closed_interval_clip_inside,actual_closed_interval_clip_inside] at z
      exact neg_lt_neg z
    obtain ⟨h,agrees⟩ := native_interval_monotone_identification_has_an_exact_whole_real_line_extension
      a b ab (fun t=>-h₀ t) hc.neg sh
    let negHomeo : ℝ≃ₜℝ := {
      toFun := Neg.neg
      invFun := Neg.neg
      left_inv := neg_neg
      right_inv := neg_neg
      continuous_toFun := continuous_neg
      continuous_invFun := continuous_neg }
    refine ⟨h.trans negHomeo,fun t=>?_⟩
    change -(h t.val)=h₀ t
    rw [agrees t,neg_neg]

theorem the_actual_round_rim_is_the_one_point_compactification_of_its_real_line_with_the_given_physical_point_at_infinity
    (p : ActualAngularDiskRim) :
    ∃ h : OnePoint ℝ≃ₜ ActualAngularDiskRim,h ∞=p := by
  let v := p.val
  have hv : ‖v‖=1 := by simpa only [mem_sphere,dist_zero_right] using p.property
  have hv0 : v≠0 := fun h=>by rw [h,norm_zero] at hv; exact zero_ne_one hv
  letI : Fact (Module.finrank ℝ ℂ=1+1) := ⟨Complex.finrank_real_complex⟩
  let L := (OrthonormalBasis.fromOrthogonalSpanSingleton 1 hv0).repr.toHomeomorph.trans
    nativeEuclideanRealLineHomeomorphism
  let e := L.symm.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hv)
  exact ⟨e,rfl⟩

theorem the_actual_two_compact_marked_lines_transport_their_closed_interval_arc_by_an_infinity_preserving_rim_homeomorphism
    {a b c d : ℝ} (ab : a≤b)
    (U V : OnePoint ℝ≃ₜ ActualAngularDiskRim) (j : Icc a b≃ₜ Icc c d) :
    ∃ F : ActualAngularDiskRim≃ₜ ActualAngularDiskRim,
      F (U ∞)=V ∞ ∧ ∀ t : Icc a b,F (U (t.val:OnePoint ℝ))=V (((j t).val:ℝ):OnePoint ℝ) := by
  obtain ⟨e,same⟩ := any_actual_closed_real_interval_homeomorphism_extends_to_the_whole_real_line_with_its_values_unchanged ab j
  let F := U.symm.trans (e.onePointCongr.trans V)
  refine ⟨F,?_,?_⟩
  · change V (e.onePointCongr (U.symm (U ∞)))=V ∞
    rw [U.symm_apply_apply]
    rfl
  · intro t
    change V (e.onePointCongr (U.symm (U (t.val:OnePoint ℝ))))=_
    rw [U.symm_apply_apply]
    change V ((e t.val:ℝ):OnePoint ℝ)=_
    rw [same t]

#print axioms any_actual_closed_real_interval_homeomorphism_extends_to_the_whole_real_line_with_its_values_unchanged
#print axioms the_actual_round_rim_is_the_one_point_compactification_of_its_real_line_with_the_given_physical_point_at_infinity
#print axioms the_actual_two_compact_marked_lines_transport_their_closed_interval_arc_by_an_infinity_preserving_rim_homeomorphism
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
