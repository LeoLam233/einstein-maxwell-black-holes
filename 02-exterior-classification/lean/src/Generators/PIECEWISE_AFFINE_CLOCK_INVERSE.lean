import TOD6_HORIZON_GENERATOR_PIECEWISE_AFFINE_CLOCK_STRICT_MONO
import CHRONOLOGY_LOCAL_ENDPOINT_ARITHMETIC_R2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Set
open scoped Topology

namespace EMClassification

/-- Closed-interval topological readback of the true coordinate time of a
causal curve. No derivative is imposed at the two original endpoints. -/
theorem truePiecewiseTemporalParameterHomeomorph (K : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    {τ dτ : ℝ → ℝ} (hc : ContinuousOn τ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ K → HasDerivAt τ (dτ t) t)
    (hp : ∀ t ∈ Ioo a b, t ∉ K → 0 < dτ t) :
    ∃ e : Icc a b ≃ₜ Icc (τ a) (τ b), ∀ t, (e t).val = τ t.val := by
  classical
  have hmono : StrictMonoOn τ (Icc a b) := by
    intro x hx y hy hxy
    exact horizon_piecewise_affine_clock_strictly_mono K τ dτ hxy
      (hc.mono (Icc_subset_Icc hx.1 hy.2))
      (fun t ht htK => ⟨hd t ⟨hx.1.trans_lt ht.1,ht.2.trans_le hy.2⟩ htK,
        hp t ⟨hx.1.trans_lt ht.1,ht.2.trans_le hy.2⟩ htK⟩)
  have him := hc.image_Icc_of_monotoneOn hab hmono.monotoneOn
  let F : Icc a b → Icc (τ a) (τ b) := fun t =>
    ⟨τ t.val, him ▸ mem_image_of_mem τ t.property⟩
  have hinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    exact hmono.injOn x.property y.property (congrArg Subtype.val hxy)
  have hsurj : Function.Surjective F := by
    intro y
    have hy : y.val ∈ τ '' Icc a b := him.symm ▸ y.property
    obtain ⟨x,hx,hxy⟩ := hy
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  let B : Icc a b ≃ Icc (τ a) (τ b) := Equiv.ofBijective F ⟨hinj,hsurj⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp hc
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc a b ≃ₜ Icc (τ a) (τ b) :=
    Continuous.homeoOfEquivCompactToT2 (f := B) hF
  exact ⟨e,fun _ => rfl⟩

/-- The scalar inverse is that of true coordinate time; outside its interval
the function is continuously clamped only to give a global real domain. -/
theorem truePiecewiseTemporalParameterInverse (K : Finset ℝ) {a b : ℝ} (hab : a < b)
    {τ dτ : ℝ → ℝ} (hc : ContinuousOn τ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ K → HasDerivAt τ (dτ t) t)
    (hp : ∀ t ∈ Ioo a b, t ∉ K → 0 < dτ t) :
    ∃ ζ : ℝ → ℝ, Continuous ζ ∧
      (∀ s ∈ Icc (τ a) (τ b), ζ s ∈ Icc a b ∧ τ (ζ s) = s) ∧
      ∀ s ∈ Ioo (τ a) (τ b), ζ s ∈ Ioo a b ∧ (ζ s ∉ K → HasDerivAt ζ (dτ (ζ s))⁻¹ s) := by
  obtain ⟨e,he⟩ := truePiecewiseTemporalParameterHomeomorph K hab.le hc hd hp
  have hτ : τ a ≤ τ b := by
    have hh := (e ⟨a,le_rfl,hab.le⟩).property.2
    rwa [he] at hh
  let f : Icc (τ a) (τ b) → ℝ := fun s => (e.symm s).val
  let ζ : ℝ → ℝ := IccExtend hτ f
  have hz : Continuous ζ := continuous_IccExtend_iff.mpr (continuous_subtype_val.comp e.symm.continuous)
  have hback (s : ℝ) (hs : s ∈ Icc (τ a) (τ b)) : ζ s ∈ Icc a b ∧ τ (ζ s) = s := by
    change IccExtend hτ f s ∈ Icc a b ∧ τ (IccExtend hτ f s) = s
    rw [IccExtend_of_mem hτ f hs]
    refine ⟨(e.symm ⟨s,hs⟩).property,?_⟩
    exact (he (e.symm ⟨s,hs⟩)).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨s,hs⟩))
  refine ⟨ζ,hz,hback,?_⟩
  intro s hs
  obtain ⟨hζ,heq⟩ := hback s ⟨hs.1.le,hs.2.le⟩
  have hζ' : ζ s ∈ Ioo a b := by
    constructor
    · rcases hζ.1.lt_or_eq with hlt | hh
      · exact hlt
      · exact False.elim (hs.1.ne (by rwa [← hh] at heq))
    · rcases hζ.2.lt_or_eq with hlt | hh
      · exact hlt
      · have hh' : τ b = s := by rwa [hh] at heq
        exact False.elim (hs.2.ne hh'.symm)
  have hfg : ∀ᶠ y in 𝓝 s, τ (ζ y) = y := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    exact (hback y ⟨hy.1.le,hy.2.le⟩).2
  exact ⟨hζ',fun hK => HasDerivAt.of_local_left_inverse hz.continuousAt (hd (ζ s) hζ' hK) (hp (ζ s) hζ' hK).ne' hfg⟩

end EMClassification
#print axioms EMClassification.truePiecewiseTemporalParameterHomeomorph
#print axioms EMClassification.truePiecewiseTemporalParameterInverse
