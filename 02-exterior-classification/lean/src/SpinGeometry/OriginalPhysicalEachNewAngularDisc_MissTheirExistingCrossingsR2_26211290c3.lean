import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.DiscreteSubset

/-! When recording true chart discs on the actual compact angular surface,
their radius interval may be chosen first to preserve the old cover. Then
one radius simultaneously avoids critical values on all the old compact
contour arcs and avoids the radii of the already registered double points.
The intersections on these very charts are finite. No surface classification
or global triangulation of the spacetime is used in this step. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false

private theorem actual_native_contour_critical_radii_are_null
    (f : ℝ→ℝ) (K : Set ℝ) (diff : ∀ x∈K,DifferentiableAt ℝ f x) :
    volume (f '' {x | x∈K ∧ deriv f x=0})=0 := by
  let S := {x | x∈K ∧ deriv f x=0}
  have hf : ∀ (x : ℝ),x∈S→HasFDerivWithinAt f (0 : ℝ→L[ℝ]ℝ) S x := by
    intro x hx
    have d := (diff x hx.1).hasDerivAt
    have eq : deriv f x=0 := hx.2
    rw [eq] at d
    have e : ContinuousLinearMap.toSpanSingleton ℝ (0:ℝ)=(0 : ℝ→L[ℝ]ℝ) := by
      ext t
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    simpa only [e] using d.hasFDerivAt.hasFDerivWithinAt (s:=S)
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (volume : Measure ℝ) hf
    (fun _ _=>by
      change LinearMap.det (0 : ℝ→ₗ[ℝ]ℝ)=0
      simp [LinearMap.det_zero])

private theorem actual_native_contour_hits_of_one_regular_radius_are_finite
    (f : ℝ→ℝ) (K : Set ℝ) (Kc : IsCompact K) (fc : ContinuousOn f K) (r : ℝ)
    (regular : ∀ x∈K,f x=r→DifferentiableAt ℝ f x ∧ deriv f x≠0) :
    {x | x∈K ∧ f x=r}.Finite := by
  let S := {x | x∈K ∧ f x=r}
  let fK : K→ℝ := fun x=>f x.val
  have fKc : Continuous fK := continuousOn_iff_continuous_domRestrict.mp fc
  letI : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  have h : IsCompact (fK ⁻¹' {r}) := (isClosed_singleton.preimage fKc).isCompact
  have same : (Subtype.val : K→ℝ) '' (fK ⁻¹' {r})=S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  have Hc : IsCompact S := same ▸ h.image continuous_subtype_val
  apply Hc.finite
  apply isDiscrete_iff_nhdsNE.mpr
  intro x hx
  have D := regular x hx.1 hx.2
  have away : ∀ᶠ y in 𝓝[≠] x,f y≠r := D.1.hasDerivAt.eventually_ne D.2
  have a := away.filter_mono (inf_le_left : 𝓝[≠] x ⊓ 𝓟 S ≤ 𝓝[≠] x)
  have b : ∀ᶠ y in 𝓝[≠] x ⊓ 𝓟 S,y∈S :=
    (show ∀ᶠ y in 𝓟 S,y∈S from Filter.mem_principal_self S).filter_mono inf_le_right
  apply Filter.eventually_false_iff_eq_bot.mp
  filter_upwards [a,b] with y hy hS
  exact hy hS.2

theorem the_same_actual_angular_disc_admits_a_radius_transverse_to_every_registered_old_contour_arc_with_only_finitely_many_hits_and_no_old_double_points
    {X I : Type*} [Countable I]
    (radius : X→ℝ) (γ : I→ℝ→X) (windows : I→Set ℝ)
    (compact : ∀i,IsCompact (windows i))
    (cont : ∀i,ContinuousOn (radius ∘ γ i) (windows i))
    (diff : ∀i x,x∈windows i→DifferentiableAt ℝ (radius ∘ γ i) x)
    (oldCrossings : Set X) (old : oldCrossings.Countable)
    (a b : ℝ) (ab : a<b) :
    ∃ r∈Ioo a b,(∀ q∈oldCrossings,radius q≠r) ∧
      ∀i,(∀x∈windows i,radius (γ i x)=r→deriv (radius ∘ γ i) x≠0) ∧
        {x | x∈windows i ∧ radius (γ i x)=r}.Finite ∧
        (γ i '' {x | x∈windows i ∧ radius (γ i x)=r}).Finite := by
  let f (i : I) := radius ∘ γ i
  let B (i : I) := f i '' {x | x∈windows i ∧ deriv (f i) x=0}
  let bad := radius '' oldCrossings ∪ ⋃i,B i
  have null (i : I) : volume (B i)=0 :=
    actual_native_contour_critical_radii_are_null (f i) (windows i) (diff i)
  have μbad : volume bad=0 := measure_union_null ((old.image radius).measure_zero _) (measure_iUnion_null_iff.mpr null)
  obtain ⟨r,rb,gr⟩ : ∃ r∈Ioo a b,r∉bad := by
    by_contra! all
    have h := measure_mono (μ:=(volume : Measure ℝ)) (show Ioo a b⊆bad from all)
    rw [μbad,Real.volume_Ioo] at h
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr ab))) h
  refine ⟨r,rb,?_,?_⟩
  · intro q hq e
    exact gr (Or.inl ⟨q,hq,e⟩)
  · intro i
    have derivative (x : ℝ) (hx : x∈windows i) (e : radius (γ i x)=r) : deriv (f i) x≠0 := by
      intro zero
      exact gr (Or.inr (mem_iUnion.mpr ⟨i,x,⟨hx,zero⟩,e⟩))
    have F := actual_native_contour_hits_of_one_regular_radius_are_finite
      (f i) (windows i) (compact i) (cont i) r (fun x hx e=>⟨diff i x hx,derivative x hx e⟩)
    exact ⟨derivative,F,F.image (γ i)⟩

#print axioms the_same_actual_angular_disc_admits_a_radius_transverse_to_every_registered_old_contour_arc_with_only_finitely_many_hits_and_no_old_double_points
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
