import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_ANNULUS
import DOC_ACTUAL_AF_NO_ESCAPE_R3
import DOC_ACTUAL_END_RADIAL_FLOOR_TRANSFER
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_arbitrary_metricFloor
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ R' ≥ E.R₀, ∀ x : SpaceModel, R' < ‖x‖ → ∀ v : SpaceModel,
      (1/2 : ℝ) * ‖v‖^2 ≤ H.g (E.ι x)
        (mfderiv CutModel STModel E.ι x v)
        (mfderiv CutModel STModel E.ι x v) := by
  obtain ⟨Q,_,paid⟩ := actualAF_quadratic_floor E.af
  refine ⟨max E.R₀ Q,le_max_left _ _,?_⟩
  intro x hx v
  have h₀ := (le_max_left E.R₀ Q).trans_lt hx
  have openTail : IsOpen {y : SpaceModel | E.R₀ < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  have smooth : ContMDiffAt CutModel STModel ∞ E.ι x :=
    E.smooth.contMDiffAt (openTail.mem_nhds h₀)
  exact (paid x ((le_max_right E.R₀ Q).trans_lt hx) v).trans_eq
    (endH_quadratic_is_actual H.g E.ι x smooth v)


theorem ClassificationInput.other_end_actualAFRadius_jet_of_physicalSpeed
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (γ : ℝ → S) (s D : ℝ)
    (hγ : MDifferentiableAt RModel CutModel γ s) (hsite : γ s ∈ E.site)
    (hD : 0 ≤ D)
    (hfloor : ∀ v : SpaceModel,
      (1/2:ℝ)*‖v‖^2 ≤ H.g (E.ι (E.cutChartInverse (γ s)))
        (mfderiv CutModel STModel E.ι (E.cutChartInverse (γ s)) v)
        (mfderiv CutModel STModel E.ι (E.cutChartInverse (γ s)) v))
    (hQ : H.g ((H.cut.inclusion ∘ γ) s) (velocity (H.cut.inclusion ∘ γ) s)
      (velocity (H.cut.inclusion ∘ γ) s) ≤ D^2/2) :
    DifferentiableAt ℝ (fun t => ‖E.cutChartInverse (γ t)‖) s ∧
      |deriv (fun t => ‖E.cutChartInverse (γ t)‖) s| ≤ D := by
  let X : ℝ → SpaceModel := E.cutChartInverse ∘ γ
  let c : ℝ → M := H.cut.inclusion ∘ γ
  let d : ℝ → M := E.ι ∘ X
  have hxs : E.R₀ < ‖X s‖ := E.chartInv hsite
  have hXpos : 0 < ‖X s‖ := E.R₀_pos.trans hxs
  have hInv : MDifferentiableAt CutModel CutModel E.cutChartInverse (γ s) :=
    (E.chartInverseSmooth.contMDiffAt (E.site_open.mem_nhds hsite)).mdifferentiableAt (by simp)
  have hXm : MDifferentiableAt RModel CutModel X s := hInv.comp s hγ
  have hXd : DifferentiableAt ℝ X s := mdifferentiableAt_iff_differentiableAt.mp hXm
  let v : SpaceModel := fderiv ℝ X s 1
  have hXv : HasDerivAt X v s := hXd.hasFDerivAt.hasDerivAt
  have hXmv : mfderiv RModel CutModel X s (show TangentSpace RModel s from (1:ℝ)) = v := by
    change mfderiv RModel CutModel X s (1:ℝ) = _
    simp only [mfderiv_eq_fderiv,v]
    rfl
  have hI : MDifferentiableAt CutModel STModel E.ι (X s) :=
    (E.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hxs)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp s hI hXm
  have hvel : (show SpaceTimeModel from velocity d s) =
      (show SpaceTimeModel from mfderiv CutModel STModel E.ι (X s) v) := by
    change mfderiv RModel STModel (E.ι ∘ X) s (show TangentSpace RModel s from (1:ℝ)) = _
    rw [hcomp,ContinuousLinearMap.comp_apply]
    exact congrArg (fun w : SpaceModel => mfderiv CutModel STModel E.ι (X s) w) hXmv
  have hev : d =ᶠ[nhds s] c := by
    filter_upwards [hγ.continuousAt (E.site_open.mem_nhds hsite)] with t ht
    have ht' : γ t ∈ E.site := ht
    change E.ι (X t) = H.cut.inclusion (γ t)
    exact (E.sameCut (E.chartInv ht')).trans (congrArg H.cut.inclusion (E.chartRight ht'))
  have hdvel : (show SpaceTimeModel from velocity d s) =
      (show SpaceTimeModel from velocity c s) := by
    have hm := hev.mfderiv_eq (I:=RModel) (I':=STModel)
    exact congrArg (fun L : ℝ →L[ℝ] SpaceTimeModel => L 1) hm
  have hphys : H.g (d s) (velocity d s) (velocity d s) =
      H.g (c s) (velocity c s) (velocity c s) :=
    (congrArg₂ (fun u w : SpaceTimeModel => H.g (d s) u w) hdvel hdvel).trans
      (congrArg (fun p : M => H.g p (velocity c s) (velocity c s)) hev.self_of_nhds)
  have hflow : (1/2:ℝ)*‖v‖^2 ≤ H.g (d s) (velocity d s) (velocity d s) :=
    (hfloor v).trans_eq ((congrArg₂ (fun u w : SpaceTimeModel => H.g (d s) u w) hvel hvel).symm)
  have hsq : ‖v‖^2 ≤ D^2 := by linarith only [hflow.trans (hphys.le.trans hQ)]
  have hv : ‖v‖ ≤ D := (sq_le_sq₀ (norm_nonneg v) hD).mp hsq
  obtain ⟨ha,hb⟩ := actualCutRadius_deriv_of_hasDerivAt X s v hXv hXpos
  exact ⟨ha,hb.trans hv⟩

theorem ClassificationInput.other_end_actualAFTail_noEscape
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ R₁ : ℝ, E.R₀ < R₁ ∧ ∀ R₂ : ℝ, R₁ ≤ R₂ → ∀ (γ : ℝ → S) (D : ℝ),
      Continuous γ → 0 ≤ D →
      (∀ s ∈ Ioo (0:ℝ) 1, MDifferentiableAt RModel CutModel γ s) →
      (∀ s ∈ Ioo (0:ℝ) 1, H.g ((H.cut.inclusion ∘ γ) s)
        (velocity (H.cut.inclusion ∘ γ) s) (velocity (H.cut.inclusion ∘ γ) s) ≤ D^2/2) →
      γ 0 ∈ E.site →
      R₂ + D < ‖E.cutChartInverse (γ 0)‖ →
      MapsTo γ (Icc (0:ℝ) 1)
        (E.cutChart '' {u : SpaceModel | R₂ ≤ ‖u‖}) := by
  obtain ⟨R,hR,hfloor⟩ := H.other_end_arbitrary_metricFloor E
  let R₁ := R+1
  have hlt : R < R₁ := by dsimp [R₁]; linarith
  refine ⟨R₁,hR.trans_lt hlt,?_⟩
  intro R₂ h12 γ D hγ hD hdiff hspeed hs0 hfar
  have hlt₂ : R < R₂ := hlt.trans_le h12
  have hR₀ : E.R₀ < R₂ := hR.trans_lt hlt₂
  let B := ‖E.cutChartInverse (γ 0)‖ + D + 1
  have hhigh : ‖E.cutChartInverse (γ 0)‖+D < B := by dsimp [B]; linarith
  have hlow : R₂ < ‖E.cutChartInverse (γ 0)‖ - D := by linarith
  have hAnn := H.other_end_actualAFCutPath_staysAnnulus E γ hγ hR₀ hD hs0 hlow hhigh (by
    intro s hs ha
    obtain ⟨u,hu,hsu⟩ := ha
    have hu' : E.R₀ < ‖u‖ := hR₀.trans_le hu.1
    have hsite : γ s ∈ E.site := by
      rw [←hsu]
      exact E.chartTo hu'
    have hXs : E.cutChartInverse (γ s) = u := by
      rw [←hsu]
      exact E.chartLeft hu'
    exact H.other_end_actualAFRadius_jet_of_physicalSpeed E γ s D (hdiff s hs) hsite hD
      (by rw [hXs]; exact hfloor u (hlt₂.trans_le hu.1)) (hspeed s hs))
  intro t ht
  obtain ⟨u,hu,he⟩ := hAnn ht
  exact ⟨u,hu.1,he⟩
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_arbitrary_metricFloor
#print axioms EMClassification.ClassificationInput.other_end_actualAFRadius_jet_of_physicalSpeed
#print axioms EMClassification.ClassificationInput.other_end_actualAFTail_noEscape
