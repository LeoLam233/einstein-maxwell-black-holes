import INPUT_FOUNDATION
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

namespace EMClassification

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jointChartSpatialDifferential_eq_slice (G : ℝ × E → F) (t : ℝ) (z w : E)
    (hg : DifferentiableAt ℝ G (t,z)) :
    fderiv ℝ (fun y : E => G (t,y)) z w = fderiv ℝ G (t,z) (0,w) := by
  have hd := (hasFDerivAt_const (𝕜:=ℝ) t z).prodMk (hasFDerivAt_id (𝕜:=ℝ) z)
  have hh := (hg.hasFDerivAt.comp z hd).fderiv
  exact congrArg (fun L : E →L[ℝ] F => L w) hh

theorem jointChartTimeDifferential_eq_slice (G : ℝ × E → F) (t a : ℝ) (z : E)
    (hg : DifferentiableAt ℝ G (t,z)) :
    fderiv ℝ (fun b : ℝ => G (b,z)) t a = fderiv ℝ G (t,z) (a,0) := by
  have hd := (hasFDerivAt_id (𝕜:=ℝ) t).prodMk (hasFDerivAt_const (𝕜:=ℝ) z t)
  have hh := (hg.hasFDerivAt.comp t hd).fderiv
  exact congrArg (fun L : ℝ →L[ℝ] F => L a) hh

theorem jointChartDifferential_eval_continuousOn
    (G : ℝ × E → F) {U : Set (ℝ × E)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G U) (v : ℝ × E) :
    ContinuousOn (fun a => fderiv ℝ G a v) U := by
  have hc : ContinuousOn (fun _ : ℝ × E => v) U := continuousOn_const
  have hwithin := (hG.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).clm_apply hc
  refine hwithin.congr ?_
  intro a ha
  have he : fderivWithin ℝ G U a = fderiv ℝ G a := fderivWithin_of_isOpen hU ha
  exact congrArg (fun L : (ℝ × E) →L[ℝ] F => L v) he.symm

/-- Read the differential in the spatial slot of the actual joint written
stationary chart, on one fixed source point and spatial tangent. Its
continuity comes from the original joint C¹ map, not from separate smoothness
of each stationary translate. -/
theorem jointChartSpatialDifferential_continuousOn
    (G : ℝ × E → F) {U : Set (ℝ × E)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G U) (z w : E) {J : Set ℝ}
    (hJ : Set.MapsTo (fun t : ℝ => (t,z)) J U) :
    ContinuousOn (fun t => fderiv ℝ G (t,z) (0,w)) J := by
  have he : Continuous (fun t : ℝ => (t,z)) := continuous_id.prodMk continuous_const
  exact (jointChartDifferential_eval_continuousOn G hU hG (0,w)).comp he.continuousOn hJ

end EMClassification

open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- Real chart coordinates reconstruct the same physical tangent via the
inverse derivative, in the actual boundaryless model. -/
theorem physicalTangent_chart_right_inverse (p : M) (z : SpaceTimeModel)
    (hz : z ∈ (extChartAt STModel p).target)
    (u : TVec ((extChartAt STModel p).symm z)) :
    let e := extChartAt STModel p
    mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm z
      (mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (e.symm z) u) = u := by
  let e := extChartAt STModel p
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I:=STModel) (x:=p) hz
  have hrange : Set.range STModel = Set.univ := by simp [STModel]
  rw [hrange,mfderivWithin_univ] at h
  exact congrArg (fun L : TVec (e.symm z) →L[ℝ] TVec (e.symm z) => L u) h

theorem physicalTangent_chart_right_inverse_at_source (p y : M)
    (hy : y ∈ (extChartAt STModel p).source) (w : TVec y) :
    let e := extChartAt STModel p
    mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm (e y)
      (mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e y w) = w := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I:=STModel) (x:=p) hy
  have hrange : Set.range STModel = Set.univ := by simp [STModel]
  rw [hrange,mfderivWithin_univ] at h
  exact congrArg (fun L : TVec y →L[ℝ] TVec y => L w) h

/-- Actual metric, actual frame and actual chart return the same pairing;
no choice of an unrelated orthonormal frame enters the continuity proof. -/
theorem physicalPairing_inverse_chart (g : MetricField M) (p : M) (z : SpaceTimeModel)
    (hz : z ∈ (extChartAt STModel p).target)
    (u v : TVec ((extChartAt STModel p).symm z)) :
    let e := extChartAt STModel p
    g (e.symm z)
      (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm z (mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (e.symm z) u))
      (mfderiv 𝓘(ℝ, SpaceTimeModel) STModel e.symm z (mfderiv STModel 𝓘(ℝ, SpaceTimeModel) e (e.symm z) v)) =
    g (e.symm z) u v := by
  let e := extChartAt STModel p
  let Q : TVec (e.symm z) → TVec (e.symm z) := fun a =>
    mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm z
      (mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (e.symm z) a)
  have hu : Q u = u := physicalTangent_chart_right_inverse p z hz u
  have hv : Q v = v := physicalTangent_chart_right_inverse p z hz v
  exact congrArg₂ (fun a b : TVec (e.symm z) => g (e.symm z) a b) hu hv

/-- Read the derivative of the real written chart from the two actual chart
maps and the same physical map. This is an equality of the true derivative
slots, not a new map with the same coordinate values. -/
theorem writtenChart_actual_chain (f : M → M) (p q : M) (z w : SpaceTimeModel)
    (hz : z ∈ (extChartAt STModel p).target)
    (hf : MDifferentiableAt STModel STModel f ((extChartAt STModel p).symm z))
    (hq : f ((extChartAt STModel p).symm z) ∈ (chartAt SpaceTimeModel q).source) :
    let e := extChartAt STModel p
    let d := extChartAt STModel q
    mfderiv 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) (d ∘ (f ∘ e.symm)) z w =
      mfderiv STModel 𝓘(ℝ,SpaceTimeModel) d (f (e.symm z))
        (mfderiv STModel STModel f (e.symm z)
          (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm z w)) := by
  let e := extChartAt STModel p
  let d := extChartAt STModel q
  have hrange : Set.range STModel = Set.univ := by simp [STModel]
  have he := mdifferentiableWithinAt_extChartAt_symm (I:=STModel) (x:=p) hz
  rw [hrange, mdifferentiableWithinAt_univ] at he
  have hd := mdifferentiableAt_extChartAt (I:=STModel) (x:=q) hq
  have hd₁ := mfderiv_comp z hd (hf.comp z he)
  have hd₂ := mfderiv_comp z hf he
  let L := mfderiv STModel 𝓘(ℝ,SpaceTimeModel) d (f (e.symm z))
  have hh : mfderiv 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) (d ∘ (f ∘ e.symm)) z =
      L.comp ((mfderiv STModel STModel f (e.symm z)).comp
        (mfderiv 𝓘(ℝ,SpaceTimeModel) STModel e.symm z)) :=
    hd₁.trans (congrArg (fun J => L.comp J) hd₂)
  exact congrArg (fun J : TangentSpace 𝓘(ℝ,SpaceTimeModel) z →L[ℝ]
      TangentSpace 𝓘(ℝ,SpaceTimeModel) (d (f (e.symm z))) =>
    J (show TangentSpace 𝓘(ℝ,SpaceTimeModel) z from w)) hh

end EMClassification

open scoped Manifold

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [IsManifold STModel 1 M]

/-- The original joint flow written in fixed source and target charts is
Genuine C¹ in both variables on the genuine joint chart region. This pays
the `hC` of local physical pairing without any smooth-family axiom. -/
theorem stationary_written_joint_contDiffOn (φ : StationaryFlow M)
    (hφ : ContMDiff (RModel.prod STModel) STModel 1 (fun a : ℝ × M => φ.eval a.1 a.2))
    (p q : M) (U : Set (ℝ × SpaceTimeModel))
    (he : ∀ a ∈ U, a.2 ∈ (extChartAt STModel p).target)
    (hd : ∀ a ∈ U, φ.eval a.1 ((extChartAt STModel p).symm a.2) ∈ (chartAt SpaceTimeModel q).source) :
    ContDiffOn ℝ 1 (fun a : ℝ × SpaceTimeModel =>
      extChartAt STModel q (φ.eval a.1 ((extChartAt STModel p).symm a.2))) U := by
  let e := extChartAt STModel p
  let d := extChartAt STModel q
  have hf : ContMDiffOn 𝓘(ℝ,ℝ × SpaceTimeModel) RModel 1 (fun a : ℝ × SpaceTimeModel => a.1) U :=
    contMDiffOn_iff_contDiffOn.mpr contDiff_fst.contDiffOn
  have hs : ContMDiffOn 𝓘(ℝ,ℝ × SpaceTimeModel) 𝓘(ℝ,SpaceTimeModel) 1
      (fun a : ℝ × SpaceTimeModel => a.2) U :=
    contMDiffOn_iff_contDiffOn.mpr contDiff_snd.contDiffOn
  have hei : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) STModel 1 e.symm e.target :=
    contMDiffOn_extChartAt_symm p
  have hcoord : ContMDiffOn 𝓘(ℝ,ℝ × SpaceTimeModel) (RModel.prod STModel)
      1 (fun a : ℝ × SpaceTimeModel => (a.1,e.symm a.2)) U := hf.prodMk (hei.comp hs he)
  have hgall : ContMDiffOn (RModel.prod STModel) STModel 1
      (fun a : ℝ × M => φ.eval a.1 a.2) Set.univ := hφ.contMDiffOn
  have h11 : ContMDiffOn 𝓘(ℝ,ℝ × SpaceTimeModel) STModel 1
      (fun a : ℝ × SpaceTimeModel => φ.eval a.1 (e.symm a.2)) U :=
    hgall.comp hcoord (by intro a _; exact Set.mem_univ _)
  have htgt : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) 1 d (chartAt SpaceTimeModel q).source :=
    contMDiffOn_extChartAt
  exact contMDiffOn_iff_contDiffOn.mp (htgt.comp h11 hd)

end EMClassification

#print axioms EMClassification.jointChartSpatialDifferential_eq_slice
#print axioms EMClassification.jointChartTimeDifferential_eq_slice
#print axioms EMClassification.jointChartDifferential_eval_continuousOn
#print axioms EMClassification.jointChartSpatialDifferential_continuousOn
#print axioms EMClassification.physicalTangent_chart_right_inverse
#print axioms EMClassification.physicalTangent_chart_right_inverse_at_source
#print axioms EMClassification.physicalPairing_inverse_chart
#print axioms EMClassification.writtenChart_actual_chain
#print axioms EMClassification.stationary_written_joint_contDiffOn
