import C30RSeatHorizontalGlobalTensor
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p:H.outside}

def c30rOriginalBoxRead (W:ActualAffinePhysicalBox H p) (x:SpaceTimeModel):M := (W.read x).val

/-- The actual physical chart read has an invertible derivative into
the original tangent fiber, and its own vertical column is H.T. -/
theorem c30rActualStationaryBoxTangentEquiv (W:ActualAffinePhysicalBox H p) (x:SpaceTimeModel) (hx:x∈W.dom) :
    let r:=c30rOriginalBoxRead W
    ∃ J:SpaceTimeModel≃L[ℝ]TVec (r x),J.toContinuousLinearMap=mfderiv STModel STModel r x ∧ J (eAxis 0)=H.T (r x) := by
  intro r
  let e:=extChartAt STModel p.val
  let A:=mfderiv STModel STModel r x
  have rd:MDifferentiableAt STModel STModel r x :=
    ((contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn W.smooth).contMDiffAt (W.dom_open.mem_nhds hx)
      |>.mdifferentiableAt (by simp)
  have ed:MDifferentiableAt STModel STModel e (r x) := by
    have c:ContMDiffOn STModel STModel ∞ e e.source := by
      simpa only [e,extChartAt_source] using (contMDiffOn_extChartAt : ContMDiffOn STModel STModel ∞ (extChartAt STModel p.val) (chartAt SpaceTimeModel p.val).source)
    exact (c.contMDiffAt ((isOpen_extChartAt_source p.val).mem_nhds (W.physical x hx))).mdifferentiableAt (by simp)
  have cd:=((W.coordinates_smooth x hx).contDiffAt (W.dom_open.mem_nhds hx)).differentiableAt (by simp)
  have chain (v:SpaceTimeModel):fderiv ℝ W.coordinates x v=mfderiv STModel STModel e (r x) (A v) := by
    rw [←cd.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact mfderiv_comp_apply (I:=STModel) (I':=STModel) (I'':=STModel) x ed rd v
  have inj:Injective A:=by
    intro u v eq
    apply (c30rChartJetBijection W.coordinates x cd (W.unit x hx)).1
    exact (chain u).trans ((congrArg (fun y=>mfderiv STModel STModel e (r x) y) eq).trans (chain v).symm)
  have sur:Surjective A:=(LinearMap.injective_iff_surjective (f:=A.toLinearMap)).mp inj
  let J:SpaceTimeModel≃L[ℝ]TVec (r x):=(LinearEquiv.ofBijective A.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  refine ⟨J,rfl,?_⟩
  let b:=fun t:ℝ=>x+t • eAxis 0
  have z:b 0=x:=by simp [b]
  have bd:HasDerivAt b (eAxis 0) 0:=by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0)).const_add x
  have bc:mfderiv RModel STModel b 0 (1:ℝ)=eAxis 0:=by rw [bd.hasFDerivAt.hasMFDerivAt.mfderiv];change (1:ℝ) • eAxis 0=eAxis 0;rw [one_smul]
  have rr:MDifferentiableAt STModel STModel r (b 0):=z.symm ▸ rd
  have given:=mfderiv_comp_apply (I:=RModel) (I':=STModel) (I'':=STModel) 0 rr bd.differentiableAt.mdifferentiableAt (1:ℝ)
  rw [bc,z] at given
  have fixed:r∘b=(fun t=>H.flow.eval t (r x)):=funext (fun t=>W.shift x t)
  rw [fixed] at given
  have phys:mfderiv RModel STModel (fun t=>H.flow.eval t (r x)) 0 (1:ℝ)=H.T (r x):=by
    have h:=(H.complete_generator (r x)).2 0
    change mfderiv RModel STModel (fun t=>H.flow.eval t (r x)) 0 (1:ℝ)=H.T (H.flow.eval 0 (r x)) at h
    rwa [H.flow.zero] at h
  exact given.symm.trans phys

theorem c30rActualLocalPrimitiveIsReadInOriginalFiber
    (W:ActualAffinePhysicalBox H p) (Q:ActualNormalizedErnstPotentials H) (s:ℝ)
    (w:SpaceTimeModel→V4) (valid:W.c30rPrimitive Q s w) (x:SpaceTimeModel) (hx:x∈W.dom) :
    let r:=c30rOriginalBoxRead W
    ∃ l:TVec (r x)→L[ℝ]ℝ,
      (∀ v:SpaceTimeModel,l (mfderiv STModel STModel r x v)=c30rGaugeOne (w x) v) ∧
      l (H.T (r x))=1-actualPhysicalD H Q.a Q.b Q.ψ s (r x) := by
  intro r
  obtain ⟨J,dr,T⟩:=c30rActualStationaryBoxTangentEquiv W x hx
  let l:TVec (r x)→L[ℝ]ℝ:=(c30rGaugeOne (w x)).comp J.symm.toContinuousLinearMap
  refine ⟨l,?_ ,?_⟩
  · intro v
    rw [←dr]
    change c30rGaugeOne (w x) (J.symm (J v))=_
    rw [J.symm_apply_apply]
  · rw [←T]
    change c30rGaugeOne (w x) (J.symm (J (eAxis 0)))=_
    rw [J.symm_apply_apply,c30rGaugeOne_axis]
    exact valid.2.1 x hx

#print axioms c30rActualStationaryBoxTangentEquiv
#print axioms c30rActualLocalPrimitiveIsReadInOriginalFiber
end
end EMClassification.Tod4
