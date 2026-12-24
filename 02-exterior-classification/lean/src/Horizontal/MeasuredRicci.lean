import C30RSeatHorizontalOpenRegister
import C30RSeatHorizontalRicciGerm
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



/-- All sixteen Ricci slots of the same physical source metric are the
pullback of the actual pair of registered Maxwell stresses. This is
at the original admissible parameter and original point, not a formal
energy tensor supplied simultaneously with the Raychaudhuri formula. -/
theorem c30rActualRankRicciIsItsRegisteredTwoMaxwellStress
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    {q:H.outside} (W:ActualAffinePhysicalBox H q) (l:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel)
    (orient:W.c30rPositive Q) (good:W.c30rPrimitive Q s l)
    (fs:ContDiffAt ℝ ∞ F z) (jac:IsUnit (actualChartJacobian F z).det)
    (time:∀(x:SpaceTimeModel)(t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys:∀ᶠ x in 𝓝 z,F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x):
    let t:=Real.arccos s
    let P:=W.c30rMetric Q l t
    let U:=W.c30rFirst Q l t
    let V:=W.c30rSecond Q l t
    let J:=actualChartJacobian F z
    let A:=c30rSourceRankField D Q p s (c30rReadOne F l)
    Matrix.of (ricci A z)=J.transpose*((2:ℝ) • (Matrix.of (emStress P (readRealTwo U) (F z))+Matrix.of (emStress P (readRealTwo V) (F z))))*J := by
  intro t P U V J A
  let d:=registeredAngleD (W.c30rU Q) t
  let Ω:=W.dom∩{y|d y≠0}
  obtain ⟨op,sm,sy,det,field⟩:=c30rSamePhysicalRegisterHasSmoothNonsingularMetricRoom W Q s hs l orient good
  obtain ⟨V',vp,zv,fs',_,ju,_⟩:=c30rActualRereadingHasOpenSmoothJacobianRoom D p z hz W F fs jac phys
  have center:=phys.self_of_nhds
  have D0:=c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 _ (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q _ hf)
  have dn:(actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p z))≠0:=((sq_pos_of_pos D0.1).trans_le D0.2.2.1).ne'
  have dd:d (F z)=actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p z):=
    (c30rRegisteredDOnPhysicalFiber W Q (F z) center.1 s hs).trans (congrArg (actualPhysicalD H Q.a Q.b Q.ψ s) center.2)
  have iw:F z∈Ω:=⟨center.1,fun v=>dn (dd.symm.trans v)⟩
  have me:F ⁻¹' Ω∈𝓝 z:=fs.continuousAt.eventually (op.mem_nhds iw)
  obtain ⟨Y,inc,yo,zy⟩:=mem_nhds_iff.mp (show V'∩ F ⁻¹' Ω∈𝓝 z from inter_mem (vp.mem_nhds zv) me)
  have read:Matrix.of (ricci P (F z))=(2:ℝ) • (Matrix.of (emStress P (readRealTwo U) (F z))+Matrix.of (emStress P (readRealTwo V) (F z))):=by
    ext i j;exact field (F z) iw i j
  have eq:=c30rRankGermIsPullOfRegisteredElectrovac D Q p s hs z hz W l F fs time phys
  ext i j
  change ricci A z i j=_
  rw [c30rRicciOfTrueSlotGerm A (actualCoordinatePull F P) z eq i j]
  rw [actual_coordinate_Ricci_pull P F Y Ω yo op (fs'.mono (fun _ h=>(inc h).1)) (fun x hx=>(inc hx).2)
    (fun x hx=>ju x (inc hx).1) sm sy det z zy i j,read]

#print axioms c30rActualRankRicciIsItsRegisteredTwoMaxwellStress
end
end EMClassification.Tod4
