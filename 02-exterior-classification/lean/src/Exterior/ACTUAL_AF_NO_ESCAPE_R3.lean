import DOC_ACTUAL_AF_ANNULUS_EXIT_R2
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

theorem actualCutRadius_deriv_of_hasDerivAt (X : ℝ → SpaceModel) (s : ℝ)
    (v : SpaceModel) (hX : HasDerivAt X v s) (hpos : 0 < ‖X s‖) :
    DifferentiableAt ℝ (fun t => ‖X t‖) s ∧
      |deriv (fun t => ‖X t‖) s| ≤ ‖v‖ := by
  have h := hX.norm_sq.sqrt (pow_ne_zero 2 (ne_of_gt hpos))
  change HasDerivAt (fun t => Real.sqrt (‖X t‖ ^ 2))
    (2 * ⟪X s, v⟫ / (2 * Real.sqrt (‖X s‖^2))) s at h
  have hf : (fun t => Real.sqrt (‖X t‖ ^ 2)) = fun t => ‖X t‖ := by
    funext t
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hf,Real.sqrt_sq (norm_nonneg _)] at h
  have he : 2 * ⟪X s, v⟫ / (2 * ‖X s‖) = ⟪X s, v⟫ / ‖X s‖ := by
    field_simp
  rw [he] at h
  refine ⟨h.differentiableAt,?_⟩
  rw [h.deriv,abs_div,abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  calc
    |⟪X s, v⟫| ≤ ‖X s‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ = ‖v‖ * ‖X s‖ := mul_comm _ _

theorem ClassificationInput.actualAFRadius_jet_of_physicalSpeed
    (H : ClassificationInput (M:=M) (S:=S)) (γ : ℝ → S) (s D : ℝ)
    (hγ : MDifferentiableAt RModel CutModel γ s) (hsite : γ s ∈ H.selectedEnd.site)
    (hD : 0 ≤ D)
    (hfloor : ∀ v : SpaceModel,
      (1/2:ℝ)*‖v‖^2 ≤ H.g (H.selectedEnd.ι (H.selectedEnd.cutChartInverse (γ s)))
        (mfderiv CutModel STModel H.selectedEnd.ι (H.selectedEnd.cutChartInverse (γ s)) v)
        (mfderiv CutModel STModel H.selectedEnd.ι (H.selectedEnd.cutChartInverse (γ s)) v))
    (hQ : H.g ((H.cut.inclusion ∘ γ) s) (velocity (H.cut.inclusion ∘ γ) s)
      (velocity (H.cut.inclusion ∘ γ) s) ≤ D^2/2) :
    DifferentiableAt ℝ (fun t => ‖H.selectedEnd.cutChartInverse (γ t)‖) s ∧
      |deriv (fun t => ‖H.selectedEnd.cutChartInverse (γ t)‖) s| ≤ D := by
  let E := H.selectedEnd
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

theorem ClassificationInput.actualAFTail_noEscape
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ R₁ : ℝ, H.R ≤ R₁ ∧ ∀ R₂ : ℝ, R₁ ≤ R₂ → ∀ (γ : ℝ → S) (D : ℝ),
      Continuous γ → 0 ≤ D →
      (∀ s ∈ Ioo (0:ℝ) 1, MDifferentiableAt RModel CutModel γ s) →
      (∀ s ∈ Ioo (0:ℝ) 1, H.g ((H.cut.inclusion ∘ γ) s)
        (velocity (H.cut.inclusion ∘ γ) s) (velocity (H.cut.inclusion ∘ γ) s) ≤ D^2/2) →
      γ 0 ∈ H.selectedEnd.site →
      R₂ + D < ‖H.selectedEnd.cutChartInverse (γ 0)‖ →
      MapsTo γ (Icc (0:ℝ) 1)
        (H.selectedEnd.cutChart '' {u : SpaceModel | R₂ ≤ ‖u‖}) := by
  obtain ⟨R,hR,hfloor⟩ := H.actualSelectedEnd_metricFloor
  let R₁ := R+1
  have hlt : R < R₁ := by dsimp [R₁]; linarith
  refine ⟨R₁,hR.trans hlt.le,?_⟩
  intro R₂ h12 γ D hγ hD hdiff hspeed hs0 hfar
  have hlt₂ : R < R₂ := hlt.trans_le h12
  have hR₀ : H.selectedEnd.R₀ < R₂ := (H.beyond_original_radius.trans_le hR).trans hlt₂
  let B := ‖H.selectedEnd.cutChartInverse (γ 0)‖ + D + 1
  have hhigh : ‖H.selectedEnd.cutChartInverse (γ 0)‖+D < B := by dsimp [B]; linarith
  have hlow : R₂ < ‖H.selectedEnd.cutChartInverse (γ 0)‖ - D := by linarith
  have hAnn := H.actualAFCutPath_staysAnnulus γ hγ hR₀ hD hs0 hlow hhigh (by
    intro s hs ha
    obtain ⟨u,hu,hsu⟩ := ha
    have hu' : H.selectedEnd.R₀ < ‖u‖ := hR₀.trans_le hu.1
    have hsite : γ s ∈ H.selectedEnd.site := by
      rw [←hsu]
      exact H.selectedEnd.chartTo hu'
    have hXs : H.selectedEnd.cutChartInverse (γ s) = u := by
      rw [←hsu]
      exact H.selectedEnd.chartLeft hu'
    exact H.actualAFRadius_jet_of_physicalSpeed γ s D (hdiff s hs) hsite hD
      (by rw [hXs]; exact hfloor u (hlt₂.trans_le hu.1)) (hspeed s hs))
  intro t ht
  obtain ⟨u,hu,he⟩ := hAnn ht
  exact ⟨u,hu.1,he⟩
end EMClassification

#print axioms EMClassification.actualCutRadius_deriv_of_hasDerivAt
#print axioms EMClassification.ClassificationInput.actualAFRadius_jet_of_physicalSpeed
#print axioms EMClassification.ClassificationInput.actualAFTail_noEscape
