import integration_tod3.StationaryActualGlobalThetaClosed

/-! The physical contraction of the global Theta is the differential
of the same physical norm-square of chi. Transport through a true
oriented box is injective on full covectors, with no restriction at
chi = 0 and no global primitive assumed. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform StationaryPrimitive Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

theorem actual_covector_agrees_from_coordinate_axes (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (hf : DifferentiableAt ℝ f x) (hJ : IsUnit (actualChartJacobian f x).det)
    (A B : SpaceTimeModel →L[ℝ] ℝ)
    (h : ∀ i,A (fderiv ℝ f x (eAxis i))=B (fderiv ℝ f x (eAxis i))) : A=B := by
  have eval (L : SpaceTimeModel →L[ℝ] ℝ) (u : SpaceTimeModel) :
      L u=∑ a,u a*L (eAxis a) := by
    calc
      L u=L (∑ a,u a • eAxis a) := congrArg L (sum_smul_eAxis u).symm
      _=_ := by simp only [map_sum,map_smul,smul_eq_mul]
  have E (L : SpaceTimeModel →L[ℝ] ℝ) (i : Ix4) :
      coordinatePullVector (actualChartJacobian f x) (fun a=>L (eAxis a)) i
        =L (fderiv ℝ f x (eAxis i)) := by
    rw [eval L (fderiv ℝ f x (eAxis i))]
    exact Finset.sum_congr rfl (fun a _=>by rw [actual_axis_jacobian f x hf])
  have R : (fun a=>A (eAxis a))=(fun a=>B (eAxis a)) := by
    apply actual_coordinatePullVector_injective (actualChartJacobian f x) hJ
    funext i
    rw [E,E,h]
  ext u
  rw [eval A u,eval B u]
  exact Finset.sum_congr rfl (fun a _=>congrArg (fun v : Ix4→ℝ=>u a*v a) R)

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def actualPhysicalD (H : ClassificationInput (M:=M) (S:=S)) (a b ψ : M→ℝ) (s : ℝ) : M→ℝ :=
  Complex.normSq ∘ actualPhysicalChi H a b ψ s

theorem ActualNormalizedErnstPotentials.old_physicalD_differentiable
    {H : ClassificationInput (M:=M) (S:=S)} (Q : ActualNormalizedErnstPotentials H)
    (s : ℝ) (p : M) (x : SpaceTimeModel)
    (hx : x∈(extChartAt STModel p).target) (hd : (extChartAt STModel p).symm x∈H.outside) :
    DifferentiableAt ℝ (actualPhysicalD H Q.a Q.b Q.ψ s ∘ (extChartAt STModel p).symm) x := by
  let e := extChartAt STModel p
  let χ := actualPhysicalChi H Q.a Q.b Q.ψ s ∘ e.symm
  have ED := actual_oldPhysicalErnst_differentiable H Q.o Q.a Q.b Q.ψ p x hx hd
    Q.aDeriv Q.bDeriv Q.twistDeriv
  have eχ : χ=(fun y=>((1+(s:ℂ))/2)+(((s:ℂ)-1)/2)*(actualPhysicalErnst H Q.a Q.b Q.ψ (e.symm y))) := by
    funext y
    simp only [χ,actualPhysicalChi,denominator,Function.comp_apply]
    ring
  have cD : DifferentiableAt ℝ χ x := by
    rw [eχ]
    exact (differentiableAt_const _).add (ED.const_mul _)
  have qr : DifferentiableAt ℝ (fun y=>(χ y).re) x := Complex.reCLM.differentiableAt.comp x cD
  have qi : DifferentiableAt ℝ (fun y=>(χ y).im) x := Complex.imCLM.differentiableAt.comp x cD
  change DifferentiableAt ℝ (fun y=>Complex.normSq (χ y)) x
  simp only [Complex.normSq_apply]
  exact (qr.mul qr).add (qi.mul qi)

set_option maxHeartbeats 1500000 in
theorem ActualNormalizedErnstPotentials.physicalTheta_contracts_to_dD
    {H : ClassificationInput (M:=M) (S:=S)} (Q : ActualNormalizedErnstPotentials H)
    (s : ℝ) (p : H.outside) :
    HasMFDerivAt STModel RModel (actualPhysicalD H Q.a Q.b Q.ψ s) p.val
      (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s p.val (H.T p.val)) := by
  obtain ⟨W,orient,C,_⟩ := Q.local_physical_action p
  let x := actualAxisRepack.symm (0,W.q)
  have hx : x∈W.dom := (actual_affineTimeCell_geometry W.q W.radius W.radius_pos).2.2.1
  let e := extChartAt STModel p.val
  let z := W.coordinates x
  let D := actualPhysicalD H Q.a Q.b Q.ψ s
  let Dold := D ∘ e.symm
  let DW := fun y=>Complex.normSq (registeredPrimitiveChi (originalU (W.originalErnst Q.a Q.b Q.ψ)) s y)
  let Θ := actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s
  let B := coordTensor Θ p.val
  let L := chartB B z (writtenGenerator H.flow p.val z)
  have loc : ∀ᶠ y in 𝓝 x,y∈W.dom := W.dom_open.mem_nhds hx
  have Dz : DifferentiableAt ℝ Dold z :=
    Q.old_physicalD_differentiable s p.val z (W.chart_original_domain hx).1 (W.chart_original_domain hx).2
  have fd : DifferentiableAt ℝ W.coordinates x :=
    ((W.coordinates_smooth x hx).contDiffAt loc).differentiableAt (by simp)
  have dg : DW =ᶠ[𝓝 x] Dold ∘ W.coordinates := loc.mono (fun y hy=>by
    have ey : e.symm (W.coordinates y)=(W.read y).val := e.left_inv (W.physical y hy)
    simp only [DW,Dold,D,actualPhysicalD,Function.comp_apply]
    rw [ey]
    unfold registeredPrimitiveChi originalU actualPhysicalChi
    rw [W.ernst_reads_global Q.a Q.b Q.ψ y hy])
  have WD : HasFDerivAt DW ((fderiv ℝ Dold z).comp (fderiv ℝ W.coordinates x)) x :=
    (Dz.hasFDerivAt.comp x fd.hasFDerivAt).congr_of_eventuallyEq dg
  have L_eq : fderiv ℝ Dold z=L := by
    apply actual_covector_agrees_from_coordinate_axes W.coordinates x fd (W.unit x hx)
    intro i
    have R : W.pullOriginal Θ x 0 i=L (fderiv ℝ W.coordinates x (eAxis i)) := by
      have v := actual_coordinatePull_chartB W.coordinates B x fd 0 i
      change W.pullOriginal Θ x 0 i=_ at v
      rw [W.generator_coordinate x hx] at v
      exact v
    have r := (Q.local_theta_properties p W orient C s x hx).2 i
    change W.pullOriginal Θ x 0 i=fderiv ℝ DW x (eAxis i) at r
    rw [WD.fderiv] at r
    exact r.symm.trans R
  have Hphys : L=physicalOneCoord Θ H.T p.val z := by
    have read : mfderiv STModel STModel e.symm z (writtenGenerator H.flow p.val z)=H.T (e.symm z) := by
      rw [writtenGenerator_eq_actual H p.val z (W.chart_original_domain hx).1]
      exact physicalTangent_chart_right_inverse p.val z (W.chart_original_domain hx).1 (H.T (e.symm z))
    ext u
    change chartB B z (writtenGenerator H.flow p.val z) u=_
    rw [chartB_physical,read]
    rfl
  have z_eq : z=e p.val := by
    unfold z ActualAffinePhysicalBox.coordinates
    rw [W.center]
  have Dz' := Dz.hasFDerivAt
  rw [L_eq,Hphys,z_eq] at Dz'
  have ep : p.val∈e.source := mem_extChartAt_source p.val
  have output := actualPhysicalOneCoord_potential_readback H.T Θ p.val p.val ep Dold Dz'
  have nn : ∀ᶠ y in 𝓝 p.val,y∈e.source := (isOpen_extChartAt_source p.val).mem_nhds ep
  have eqg : D=ᶠ[𝓝 p.val] Dold ∘ e := nn.mono (fun y hy=>by
    change D y=D (e.symm (e y))
    rw [e.left_inv hy])
  exact output.congr_of_eventuallyEq eqg

#print axioms actual_covector_agrees_from_coordinate_axes
#print axioms ActualNormalizedErnstPotentials.old_physicalD_differentiable
#print axioms ActualNormalizedErnstPotentials.physicalTheta_contracts_to_dD
end
end EMClassification.Tod3.ChartCovariance

