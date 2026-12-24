import C30RSeatHorizontalFirstJets
import Mathlib.Analysis.Matrix.Normed

namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- A translation with exact identity differential transports a real
first jet, including a varying graph height; no change of section
is absorbed as an unproved equality of physical jets. -/
theorem c30rStationaryTransportJet {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SpaceTimeModel→E) (z v:SpaceTimeModel) (d : DifferentiableAt ℝ f z)
    (station : (fun x=>f (x+v))=ᶠ[𝓝 z] f) :
    DifferentiableAt ℝ f (z+v) ∧ fderiv ℝ f (z+v)=fderiv ℝ f z := by
  let t := fun x:SpaceTimeModel=>x+v
  let b := fun x:SpaceTimeModel=>x-v
  have td : HasFDerivAt t (ContinuousLinearMap.id ℝ SpaceTimeModel) z := (hasFDerivAt_id z).add_const v
  have bd : HasFDerivAt b (ContinuousLinearMap.id ℝ SpaceTimeModel) (z+v) := (hasFDerivAt_id (z+v)).sub_const v
  have h : DifferentiableAt ℝ (f∘t) z := d.congr_of_eventuallyEq station
  have bc : b (z+v)=z := add_sub_cancel_right z v
  have e : (f∘t)∘b=f := by funext y; change f ((y-v)+v)=f y; rw [sub_add_cancel]
  have hb : DifferentiableAt ℝ (f∘t) (b (z+v)) := bc.symm ▸ h
  have hd : DifferentiableAt ℝ f (z+v) := e ▸ (hb.comp (z+v) bd.differentiableAt)
  refine ⟨hd,?_⟩
  have k : fderiv ℝ (f∘t) z=fderiv ℝ f z := station.fderiv_eq
  rw [fderiv_comp z hd td.differentiableAt,td.fderiv] at k
  simpa only [ContinuousLinearMap.comp_id] using k

theorem c30rHeightSlopeIsStationary (w : SpaceModel→ℝ) (z : SpaceTimeModel) (t : ℝ) :
    c30rHeightSlope w (z+t • eAxis 0)=c30rHeightSlope w z := by
  funext i
  unfold c30rHeightSlope
  rw [actual_axisRepack_translate]

theorem c30rTrueSharpJetAtGraphHeight (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (u : SpaceModel→ℝ) (x : SpaceModel) (hx : c30rInsideSource H p (c30rHeightPoint (fun _=>0) x))
    (d : DifferentiableAt ℝ (c30rGSharpFromOriginal D Q p s) (c30rHeightPoint (fun _=>0) x)) :
    let G:=c30rGSharpFromOriginal D Q p s
    let zero:=c30rHeightPoint (fun _=>0) x
    let z:=c30rHeightPoint u x
    DifferentiableAt ℝ G z ∧ G z=G zero ∧ fderiv ℝ G z=fderiv ℝ G zero := by
  intro G zero z
  have o : IsOpen {v | c30rInsideSource H p v} := by
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    exact (isOpen_extChartAt_target p).preimage (continuous_snd.comp actualAxisRepack.continuous)
  have e : (fun y=>G (y+u x • eAxis 0))=ᶠ[𝓝 zero]G :=
    (show ∀ᶠ v in 𝓝 zero,c30rInsideSource H p v from o.mem_nhds hx).mono (fun t ht=>(c30rTrueSourceScalarFlow D Q p t ht (u x) s).2)
  have cert := c30rStationaryTransportJet G zero (u x • eAxis 0) d e
  have eq : z=zero+u x • eAxis 0 := c30rHeight_shift_of_zero u x
  rw [eq]
  exact ⟨cert.1,(c30rTrueSourceScalarFlow D Q p zero hx (u x) s).2,cert.2⟩

#print axioms c30rStationaryTransportJet
#print axioms c30rTrueSharpJetAtGraphHeight
end
end EMClassification.Tod4
