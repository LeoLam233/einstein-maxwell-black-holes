import C30RSeatHorizontalPhysicalFrame
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}


/-- A genuine stationary change from the raw graph-product chart to
any affine electrovac box at the same original point. Its extension is
chosen so that it commutes with every native time translation exactly;
only its use as a representative is restricted to the physical room.
In particular the derivative of this change cannot import a spurious
time-dependent gauge. -/
theorem c30rGraphProductRereadsActualAffineGauge (D:RestActualOriginalPhysicalEndReceipt H τ) (p:C30RBase H)
    (z:SpaceTimeModel) (hz:c30rInsideSource H p z) {q:H.outside} (W:ActualAffinePhysicalBox H q)
    (u:SpaceTimeModel) (hu:u∈W.dom) (meet:c30rOriginalBoxRead W u=c30rSourceRoom D p z):
    ∃ F:SpaceTimeModel→SpaceTimeModel,F z=u ∧ ContDiffAt ℝ ∞ F z ∧
      (∀ (x:SpaceTimeModel) (t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0) ∧
      ∀ᶠ x in 𝓝 z,F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x := by
  let r:=c30rSourceRoom D p
  let e:=extChartAt STModel q.val
  let g:=W.coordinates
  let A:=e∘r
  have wm:r z∈e.source:=by
    change c30rSourceRoom D p z ∈ (extChartAt STModel q.val).source
    rw [←meet];exact W.physical u hu
  have wmc:r z∈(chartAt SpaceTimeModel q.val).source:=by
    change r z∈(extChartAt STModel q.val).source at wm
    simpa only [extChartAt_source] using wm
  have ac:ContDiffAt ℝ ∞ A z:=contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' wmc).comp z (c30rSourceRoomSmooth D p z hz))
  have gc:ContDiffAt ℝ ∞ g u:=(W.coordinates_smooth u hu).contDiffAt (W.dom_open.mem_nhds hu)
  have dg:=gc.differentiableAt (by simp : (∞:ℕ∞ω)≠0)
  let J:SpaceTimeModel≃L[ℝ]SpaceTimeModel:=(LinearEquiv.ofBijective (fderiv ℝ g u).toLinearMap
    (c30rChartJetBijection g u dg (W.unit u hu))).toContinuousLinearEquiv
  have dj:HasFDerivAt g J.toContinuousLinearMap u:=dg.hasFDerivAt
  let K:=gc.toOpenPartialHomeomorph g dj (by simp)
  have k:u∈K.source:=gc.mem_toOpenPartialHomeomorph_source dj (by simp)
  have reg:A z=g u:=congrArg e meet.symm
  let F₀:=K.symm∘A
  have fv:F₀ z=u:=by change K.symm (A z)=u;rw [reg];exact K.left_inv k
  have sm:ContDiffAt ℝ ∞ F₀ z:=by
    have inv:ContDiffAt ℝ ∞ K.symm (g u):=gc.to_localInverse dj (by simp)
    rw [←reg] at inv;exact inv.comp z ac
  have rr:∀ᶠ x in 𝓝 z,r x∈e.source:=(c30rSourceRoomSmooth D p z hz).continuousAt.eventually ((isOpen_extChartAt_source q.val).mem_nhds wm)
  have fr:∀ᶠ x in 𝓝 z,F₀ x∈W.dom:=sm.continuousAt.eventually (W.dom_open.mem_nhds (fv.symm ▸ hu))
  have ar:∀ᶠ x in 𝓝 z,A x∈K.target:=ac.continuousAt.eventually (K.open_target.mem_nhds (reg.symm ▸ K.map_source k))
  have localRead:∀ᶠ x in 𝓝 z,c30rOriginalBoxRead W (F₀ x)=r x:=by
    filter_upwards [rr,fr,ar] with x xr xf xa
    apply e.injOn (W.physical _ xf) xr
    exact K.right_inv xa
  let T₀:ℝ:=(actualAxisRepack z).1
  let head:=fun x:SpaceTimeModel=>(actualAxisRepack x).1-T₀
  let flat:=fun x:SpaceTimeModel=>x-head x • eAxis 0
  let F:=fun x:SpaceTimeModel=>F₀ (flat x)+head x • eAxis 0
  have h0:head z=0:=sub_self _
  have b0:flat z=z:=by simp [flat,h0]
  have dc:ContDiff ℝ ∞ head:=((contDiff_fst.comp actualAxisRepack.contDiff).sub contDiff_const)
  have bc:ContDiff ℝ ∞ flat:=contDiff_id.sub (dc.smul contDiff_const)
  have fs:ContDiffAt ℝ ∞ F z:=((b0.symm ▸ sm).comp z bc.contDiffAt).add ((dc.smul contDiff_const).contDiffAt)
  have cent:F z=u:=by simp [F,b0,h0,fv]
  have inc (x:SpaceTimeModel) (t:ℝ):head (x+t • eAxis 0)=head x+t:=by
    unfold head;rw [actual_axisRepack_translate];ring
  have freeze (x:SpaceTimeModel) (t:ℝ):flat (x+t • eAxis 0)=flat x:=by
    unfold flat;rw [inc,add_smul];abel
  have time (x:SpaceTimeModel) (t:ℝ):F (x+t • eAxis 0)=F x+t • eAxis 0:=by
    unfold F;rw [freeze,inc,add_smul,add_assoc]
  refine ⟨F,cent,fs,time,?_⟩
  have bf:Tendsto flat (𝓝 z) (𝓝 z):=by
    have h:Tendsto flat (𝓝 z) (𝓝 (flat z)):=bc.continuous.continuousAt.tendsto
    rwa [b0] at h
  filter_upwards [bf.eventually localRead,fs.continuousAt.eventually (W.dom_open.mem_nhds (cent.symm ▸ hu))] with x rx fx
  refine ⟨fx,?_⟩
  change (W.read (F₀ (flat x)+head x • eAxis 0)).val=r x
  rw [W.shift]
  change H.flow.eval (head x) (c30rOriginalBoxRead W (F₀ (flat x)))=r x
  rw [rx,←c30rSourceRoomFlow D p (flat x) (head x)]
  change r ((x-head x • eAxis 0)+head x • eAxis 0)=r x
  rw [sub_add_cancel]

theorem c30rTimeAffineJet (F:SpaceTimeModel→SpaceTimeModel) (time:∀ (x:SpaceTimeModel) (t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (z:SpaceTimeModel) (t:ℝ) (d:DifferentiableAt ℝ F z) (e:DifferentiableAt ℝ F (z+t • eAxis 0)):
    fderiv ℝ F (z+t • eAxis 0)=fderiv ℝ F z := by
  let tr:=fun x:SpaceTimeModel=>x+t • eAxis 0
  have td:HasFDerivAt tr (ContinuousLinearMap.id ℝ SpaceTimeModel) z:=(hasFDerivAt_id z).add_const _
  have eq:F∘tr=(fun x=>F x+t • eAxis 0):=funext (fun x=>time x t)
  have l:HasFDerivAt (F∘tr) ((fderiv ℝ F (tr z)).comp (ContinuousLinearMap.id ℝ SpaceTimeModel)) z:=e.hasFDerivAt.comp z td
  have h:HasFDerivAt (F∘tr) (fderiv ℝ F z) z:=eq ▸ d.hasFDerivAt.add_const _
  simpa using l.unique h

#print axioms c30rGraphProductRereadsActualAffineGauge
end
end EMClassification.Tod4

