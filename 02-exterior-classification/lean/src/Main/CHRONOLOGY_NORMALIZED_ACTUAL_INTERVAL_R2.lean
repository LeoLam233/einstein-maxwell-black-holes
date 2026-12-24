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
theorem trueTemporalParameterHomeomorph {a b : ℝ} (hab : a ≤ b)
    {τ dτ : ℝ → ℝ} (hc : ContinuousOn τ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt τ (dτ t) t)
    (hp : ∀ t ∈ Ioo a b, 0 < dτ t) :
    ∃ e : Icc a b ≃ₜ Icc (τ a) (τ b), ∀ t, (e t).val = τ t.val := by
  have hmono : StrictMonoOn τ (Icc a b) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := dτ) (convex_Icc _ _) hc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact hp t ht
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
theorem trueTemporalParameterInverse {a b : ℝ} (hab : a < b)
    {τ dτ : ℝ → ℝ} (hc : ContinuousOn τ (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt τ (dτ t) t)
    (hp : ∀ t ∈ Ioo a b, 0 < dτ t) :
    ∃ ζ : ℝ → ℝ, Continuous ζ ∧
      (∀ s ∈ Icc (τ a) (τ b), ζ s ∈ Icc a b ∧ τ (ζ s) = s) ∧
      ∀ s ∈ Ioo (τ a) (τ b), ζ s ∈ Ioo a b ∧ HasDerivAt ζ (dτ (ζ s))⁻¹ s := by
  obtain ⟨e,he⟩ := trueTemporalParameterHomeomorph hab.le hc hd hp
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
  exact ⟨hζ', HasDerivAt.of_local_left_inverse hz.continuousAt
    (hd (ζ s) hζ') (hp (ζ s) hζ').ne' hfg⟩

end EMClassification

open Set

namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Use the actual time coordinate of a differentiable interior leg,
preserving both real endpoints and every original base point. -/
theorem chronologyActualNormalizedLeg (c w : ℝ → E) (τ : E →L[ℝ] ℝ)
    {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn c (Icc a b))
    (hw : ∀ t ∈ Ioo a b, HasDerivAt c (w t) t)
    (hτ : ∀ t ∈ Ioo a b, 0 < τ (w t)) :
    let T := τ ∘ c
    T a < T b ∧
    ∃ ζ : ℝ → ℝ, Continuous ζ ∧ ζ (T a)=a ∧ ζ (T b)=b ∧
      MapsTo ζ (Icc (T a) (T b)) (Icc a b) ∧
      ContinuousOn (c ∘ ζ) (Icc (T a) (T b)) ∧
      ∀ s ∈ Ioo (T a) (T b),
        ζ s ∈ Ioo a b ∧
        HasDerivAt (c ∘ ζ) ((τ (w (ζ s)))⁻¹ • w (ζ s)) s ∧
        τ ((τ (w (ζ s)))⁻¹ • w (ζ s))=1 := by
  let T := τ ∘ c
  have hT : ContinuousOn T (Icc a b) := τ.continuous.comp_continuousOn hc
  have hD (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt T (τ (w t)) t :=
    actualChartTimeJet c τ t (w t) (hw t ht)
  have hmono : StrictMonoOn T (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hT ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hD t ht).deriv]
    exact hτ t ht
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hTab := hmono ha hb hab
  obtain ⟨ζ,hζ,hζI,hζd⟩ := trueTemporalParameterInverse hab hT hD hτ
  have ha' := hζI (T a) (left_mem_Icc.mpr hTab.le)
  have hb' := hζI (T b) (right_mem_Icc.mpr hTab.le)
  have hζmap : MapsTo ζ (Icc (T a) (T b)) (Icc a b) := fun s hs => (hζI s hs).1
  refine ⟨hTab,ζ,hζ,hmono.injOn ha'.1 ha ha'.2,hmono.injOn hb'.1 hb hb'.2,
    hζmap,hc.comp hζ.continuousOn hζmap,?_⟩
  intro s hs
  obtain ⟨hi,hd⟩ := hζd s hs
  exact ⟨hi, actualNormalizedChartJet c τ ζ s (w (ζ s)) (hw (ζ s) hi) (hτ (ζ s) hi) hd⟩

end EMClassification

open Set

namespace EMClassification

variable {M : Type*} [TopologicalSpace M]

/-- Every genuine neighborhood of the actual endpoint contains a whole
closed final subinterval of the original continuous piece. -/
theorem chronologyLastSubinterval (c : ℝ → M) (U : Set M)
    (hc : ContinuousOn c (Icc (0 : ℝ) 1)) (hU : IsOpen U) (h1 : c 1 ∈ U) :
    ∃ a ∈ Ioo (0 : ℝ) 1, MapsTo c (Icc a 1) U := by
  have hct := hc 1 (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhdsWithin_iff.mp (hct (hU.mem_nhds h1))
  let r := min (δ/2) (1/2)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hδr : r ≤ δ/2 := min_le_left _ _
  have hr1 : r ≤ 1/2 := min_le_right _ _
  refine ⟨1-r, ⟨by linarith,by linarith⟩, ?_⟩
  intro t ht
  apply hδU
  refine ⟨?_,⟨by linarith [ht.1],ht.2⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
  linarith [ht.1]

end EMClassification

open Set Filter
open scoped Topology

namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A left secant has the *positive* forward direction from the earlier
point to the interior point. Its normalization does not reverse it. -/
theorem chronologyIncomingSlope_eq_forward (c : ℝ → E) (a t : ℝ) :
    slope c a t = (a-t)⁻¹ • (c a-c t) := by
  rw [slope_def_module]
  rw [← neg_sub a t, inv_neg, neg_smul, ← smul_neg, neg_sub]

theorem chronologyActualIncomingSecant (c : ℝ → E) (a a₀ : ℝ) (w : E)
    (ha : a₀<a) (hc : HasDerivAt c w a)
    (r : ℝ) (hr : 0 < r) :
    ∃ t ∈ Ioo a₀ a, dist (c t) (c a) < r ∧
      dist ((a-t)⁻¹ • (c a-c t)) w < r := by
  have hp : ∀ᶠ t in 𝓝[<] a, c t ∈ Metric.ball (c a) r :=
    hc.continuousAt.continuousWithinAt (Metric.ball_mem_nhds (c a) hr)
  have hs := actualIncomingChordDirection c a w hc (Metric.ball w r) Metric.isOpen_ball
    (Metric.mem_ball_self hr)
  have hboth : {t | c t ∈ Metric.ball (c a) r ∧ slope c a t ∈ Metric.ball w r} ∈ 𝓝[<] a :=
    hp.and hs
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hboth
  let d := min (δ/2) ((a-a₀)/2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hd₁ : d ≤ δ/2 := min_le_left _ _
  have hd₂ : d ≤ (a-a₀)/2 := min_le_right _ _
  let t := a-d
  have ht : t ∈ Ioo a₀ a := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
  have he : t ∈ Metric.ball a δ ∩ Iio a := by
    refine ⟨?_,ht.2⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
    dsimp [t]
    linarith
  obtain ⟨hct,hst⟩ := hsub he
  rw [chronologyIncomingSlope_eq_forward] at hst
  exact ⟨t,ht,hct,hst⟩

end EMClassification

#print axioms EMClassification.trueTemporalParameterHomeomorph
#print axioms EMClassification.trueTemporalParameterInverse
#print axioms EMClassification.chronologyActualNormalizedLeg
#print axioms EMClassification.chronologyLastSubinterval
#print axioms EMClassification.chronologyIncomingSlope_eq_forward
#print axioms EMClassification.chronologyActualIncomingSecant
