import TOD2_C30R_ACTUAL_THE_ONE_ORIGINAL_COMPACT_STATIC_END_REFERENCE_HAS_A_UNIFORM_PHYSICAL_LAPSE_LIMIT_AND_COLLAPSES_TO_ITS_OWN_DEVELOPED_POINT_M459
import TOD2_C30R_ACTUAL_THE_SAME_TRUE_STATIC_REFERENCE_ZERO_SHEET_HAS_ZERO_KILLING_SQUARE_AND_EVERY_ANGULAR_KILLING_PAIRING_FROM_THE_REAL_OUTSIDE_LIMIT_M454

/-! Apply the static reference endpoint limit to the actual old
two-sided ordinary chart. The real zero face and every angle
derivative come from the same physical material immersion. No
second choice of endpoint, optical metric, Hodge or stationary
time is involved. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Metric Function Tod4 RestHarmonic SpinClifford PairedGeometry MPCenters ConverseGlue StationaryRotation ChartCovariance
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
variable {M S Ω:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [TopologicalSpace Ω] [CompactSpace Ω] [PreconnectedSpace Ω] [ChartedSpace (ℝ×ℝ) Ω]
  [IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ Ω]
local notation "V" => ℝ×ℝ
local notation "X" => ℝ×(ℝ×ℝ)

theorem kn_actual_the_one_true_original_ordinary_reference_gives_its_static_developing_point_and_its_physical_lapse_limit_on_all_angles_of_the_same_old_end
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen)
    (C:ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (u:OrbitSpace H.flow H.outside→ℝ)
    (F:MetricField M) (inv:∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H D σ C u F z)
    (Y:OrbitSpace H.flow H.outside→SpaceModel)
    (reg:∀q y,y∈(C.chart q).target→ContDiffAt ℝ ∞ (Y∘(C.chart q).symm) y ∧
      (actualNativeSpatialJacobian (Y∘(C.chart q).symm) y).transpose*actualNativeSpatialJacobian (Y∘(C.chart q).symm) y=
        Real.exp (u ((C.chart q).symm y))^2 • C.metric q y)
    (W:ℝ×Ω→M) (J:ℝ×(ℝ×Ω)→M) (a:Ω) (ε:ℝ) (ep:0<ε)
    (γ:Ω→V→L[ℝ]V→L[ℝ]ℝ) (gp:∀w v,v≠0→0<γ w v v)
    (zero:∀w,J (0,w)=W w)
    (genuine:∀w,W w∈closure H.outside)
    (pos:∀r∈Ioo (0:ℝ) ε,∀w,J (r,w)∈H.outside) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let I:=𝓘(ℝ,V)
    let K:=RModel.prod I
    let L:=RModel.prod K
    let dW:=fun w=>mfderiv K STModel W w
    let N:=actualRecoveryOriginalOrbitLapse H u
    let Z:=actualRecoveryExtendDOC H (0:SpaceModel) (Y∘H.actualOrbitProjection)
    let c:=fun s:ℝ=>fun w:Ω=>J (Real.exp (-s),(0,w))
    ContMDiff CutModel STModel ∞ σ →
    (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q) →
    ContMDiff K STModel ∞ W →
    (∀r∈Ioo (-ε) ε,∀w:Ω,ContMDiffAt L STModel ∞ J (r,(0,w))) →
    (∀w,∃b:X,dW w b=H.T (W w)) →
    (∀w,∀b d:X,H.g (W w) (dW w b) (dW w d)=γ w.2 b.2 d.2) →
    ∃P:SpaceModel,∃T≥0,∃B≥0,∃A≥0,
      (∀s≥T,∀w,c s w∈H.outside ∧ ‖Z (c s w)-P‖≤B*Real.exp (-(1/2:ℝ)*s) ∧
        N (c s w)≤A*Real.exp (-(1/2:ℝ)*s)) ∧
      ∀U:Set SpaceModel,U∈𝓝 P→∃B≥T,∀s≥B,∀w,Z (c s w)∈U:=by
  let _:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro I K L dW N Z c ss wc ws js tang gram
  have native(w:ℝ×Ω):∃b:X,dW w b=D.a⁻¹ • H.T (W w):=by
    obtain ⟨b,hb⟩:=tang w
    refine ⟨D.a⁻¹ • b,?_⟩
    let Lw:X→L[ℝ]SpaceTimeModel := dW w
    change Lw (D.a⁻¹ • b)=D.a⁻¹ • (show SpaceTimeModel from H.T (W w))
    exact (map_smul Lw D.a⁻¹ b).trans (congrArg (fun v:SpaceTimeModel=>D.a⁻¹ • v) hb)
  have van:=kn_actual_the_true_old_null_screen_with_its_actual_original_Killing_tangent_pays_all_zero_angular_stationary_quotient_rows
    H D σ C u F inv W γ genuine gp ss gram native
  apply kn_actual_the_genuine_compact_connected_static_end_has_one_development_limit_and_uniform_true_positive_lapse_decay_from_the_same_old_reference_rooms
    H D σ C u F inv Y reg (fun z:ℝ×Ω=>J (z.1,(0,z.2))) a ss wc
  intro w
  let e:=chartAt V w
  let p:=W (0,w)
  let lift:=fun z:X=>(z.1,((0:ℝ),e.symm z.2))
  let j:=J∘lift
  let O₀:=Ioo (-ε) ε×ˢ e.target
  let O:=O₀∩j ⁻¹' (extChartAt STModel p).source
  have wo:w∈e.source:=mem_chart_source V w
  have ey:e w∈e.target:=e.map_source wo
  have ews:e.symm (e w)=w:=e.left_inv wo
  have op₀:IsOpen O₀:=isOpen_Ioo.prod e.open_target
  have lp(z:X)(hz:z∈O₀):ContMDiffAt 𝓘(ℝ,X) L ∞ lift z:=by
    have f:ContMDiffAt 𝓘(ℝ,X) RModel ∞ (Prod.fst:X→ℝ) z:=contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
    have g:ContMDiffAt 𝓘(ℝ,X) I ∞ (Prod.snd:X→V) z:=contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
    have h:ContMDiffAt I I ∞ e.symm z.2:=(contMDiffOn_chart_symm (I:=I) (x:=w)).contMDiffAt (e.open_target.mem_nhds hz.2)
    exact f.prodMk (contMDiffAt_const.prodMk (h.comp z g))
  have jc(z:X)(hz:z∈O₀):ContMDiffAt 𝓘(ℝ,X) STModel ∞ j z:=(js z.1 hz.1 (e.symm z.2)).comp z (lp z hz)
  have cj:ContMDiffOn 𝓘(ℝ,X) STModel ∞ j O₀:=fun z hz=>(jc z hz).contMDiffWithinAt
  have op:IsOpen O:=cj.continuousOn.isOpen_inter_preimage op₀ (isOpen_extChartAt_source p)
  have base:((0:ℝ),e w)∈O:=by
    have i0:(0:ℝ)∈Ioo (-ε) ε:=⟨neg_lt_zero.mpr ep,ep⟩
    refine ⟨⟨i0,ey⟩,?_⟩
    change J (0,(0,e.symm (e w)))∈(extChartAt STModel p).source
    rw [ews,zero]
    exact mem_extChartAt_source p
  refine ⟨e,O,p,wo,op,base,fun _ hz=>hz.2,fun z hz=>(jc z hz.1).contMDiffWithinAt,
    fun z hz hz0=>pos z.1 ⟨hz0,hz.1.1.2⟩ _,?_⟩
  intro y hy
  let q:=e.symm y
  let A:=fun b:V=>((0:ℝ),b)
  let v:=fun b:V=>((0:ℝ),e.symm b)
  have j0:j (0,y)=W (0,q):=zero _
  have eq:j∘A=W∘v:=funext fun b=>zero _
  have ha:MDifferentiableAt I 𝓘(ℝ,X) A y:=mdifferentiableAt_iff_differentiableAt.mpr (by fun_prop)
  have ev:ContMDiffAt I I ∞ e.symm y:=(contMDiffOn_chart_symm (I:=I) (x:=w)).contMDiffAt (e.open_target.mem_nhds hy.1.2)
  have vb:MDifferentiableAt I K v y:=(contMDiffAt_const.prodMk ev).mdifferentiableAt (by simp)
  have aa(b:V):mfderiv I 𝓘(ℝ,X) A y b=(0,b):=by
    have h:HasFDerivAt A ((0:V→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ V)) y:=(hasFDerivAt_const 0 y).prodMk (hasFDerivAt_id y)
    rw [mfderiv_eq_fderiv,h.fderiv] <;> rfl
  have av(b:V):mfderiv 𝓘(ℝ,X) STModel j (0,y) (0,b)=
      dW (0,q) (mfderiv I K v y b):=by
    have fj:=mfderiv_comp_apply y ((jc (0,y) hy.1).mdifferentiableAt (by simp)) ha b
    have fy:=mfderiv_comp_apply y ((ws (v y)).mdifferentiableAt (by simp)) vb b
    rw [aa b] at fj
    rw [eq] at fj
    exact fj.symm.trans fy
  have Sg:=van (0,q)
  constructor
  · change -(H.g (j (0,y)) (D.a⁻¹ • H.T (j (0,y))) (D.a⁻¹ • H.T (j (0,y))))=0
    rw [j0,Sg.1,neg_zero]
  · intro b d
    let v₂:=mfderiv I K v y b
    let w₂:=mfderiv I K v y d
    change -(H.g (j (0,y)) (D.a⁻¹ • H.T (j (0,y))) (D.a⁻¹ • H.T (j (0,y))))*
      H.g (j (0,y)) (mfderiv 𝓘(ℝ,X) STModel j (0,y) (0,b)) (mfderiv 𝓘(ℝ,X) STModel j (0,y) (0,d))+
      H.g (j (0,y)) (D.a⁻¹ • H.T (j (0,y))) (mfderiv 𝓘(ℝ,X) STModel j (0,y) (0,b))*
      H.g (j (0,y)) (D.a⁻¹ • H.T (j (0,y))) (mfderiv 𝓘(ℝ,X) STModel j (0,y) (0,d))=0
    rw [av b,av d]
    let Gj:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=H.g (j (0,y))
    let Gw:SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ:=H.g (W (0,q))
    let Tj:SpaceTimeModel:=D.a⁻¹ • H.T (j (0,y))
    let Tw:SpaceTimeModel:=D.a⁻¹ • H.T (W (0,q))
    let Nw:X→L[ℝ]SpaceTimeModel:=dW (0,q)
    have eG:Gj=Gw:=congrArg (fun z:M=>(show SpaceTimeModel→L[ℝ]SpaceTimeModel→L[ℝ]ℝ from H.g z)) j0
    have eT:Tj=Tw:=congrArg (fun z:M=>(show SpaceTimeModel from D.a⁻¹ • H.T z)) j0
    have z0:Gw Tw Tw=0:=Sg.1
    have zb:Gw Tw (Nw v₂)=0:=(Sg.2 v₂).1
    change -(Gj Tj Tj)*Gj (Nw v₂) (Nw w₂)+Gj Tj (Nw v₂)*Gj Tj (Nw w₂)=0
    rw [eG,eT,z0,zb]
    ring
end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_the_one_true_original_ordinary_reference_gives_its_static_developing_point_and_its_physical_lapse_limit_on_all_angles_of_the_same_old_end
