import C30RSeatEndsOneActualPositiveDoubleNormalHorizonRoomHasOneCommonSmoothOppositeInvariantLorentzMetricAndAlternatingFaradayTwoFormWithTheSamePhysicalExteriorAndRealizedSigns
import C30RSeatEndsTheSameSignedStationaryGeneratorOnEachPhysicalDoubleNormalPatchRetainsBothExplicitOldBoostLegsAndItsOwnOriginalSmoothAngularVelocityR2
import C30RSeatEndsTheExteriorDerivativeOfTheActualStationaryCovectorInAnyTruePositivePartOfASignedOrVirtualEndChartIsExactlyTheOriginalKomarFormOnAllFourNativeColumnsR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ × ℝ
local notation "D4" => Matrix Ix4 Ix4 ℝ
local notation "Sg" => actualGraphFaceMetricSign
local notation "Rr" => actualFaceReflectLinear

def c30rTod6TrueNormalReflectionMatrix:D4:=Matrix.diagonal Sg

theorem c30rTod6_reflection_matrix_reads_its_two_actual_normal_directions(K:D4)(i j:Ix4):
 (c30rTod6TrueNormalReflectionMatrix.transpose*K*c30rTod6TrueNormalReflectionMatrix) i j=Sg i*Sg j*K i j:=by
 simp [c30rTod6TrueNormalReflectionMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal] <;> ring

def c30rTod6ActualTensorIsSplit(K:D4):Prop:=∀i j:Ix4,Sg i*Sg j*K i j=K i j

theorem c30rTod6_split_hodge_of_the_original_genuine_measured_metric (K B:D4)(sgn:ℝ)
 (orient:sgn=1 ∨ sgn= -1)(nd:K.det<0)(g:c30rTod6ActualTensorIsSplit K)(a:c30rTod6ActualTensorIsSplit B):
 c30rTod6ActualTensorIsSplit (physicalPointDual K B sgn):=by
 classical
 let J:=c30rTod6TrueNormalReflectionMatrix
 have det:J.det=1:=by norm_num [J,c30rTod6TrueNormalReflectionMatrix,Matrix.det_diagonal,Fin.prod_univ_succ,actualGraphFaceMetricSign,actualGraphFaceSign]
 have hk:K=J.transpose*K*J:=by ext i j;exact (g i j).symm.trans (c30rTod6_reflection_matrix_reads_its_two_actual_normal_directions K i j).symm
 have hb:B=J.transpose*B*J:=by ext i j;exact (a i j).symm.trans (c30rTod6_reflection_matrix_reads_its_two_actual_normal_directions B i j).symm
 have pos:0<sgn*sgn*J.det:=by rw [det];rcases orient with e|e <;> rw [e] <;> norm_num
 have eq:=physicalPointDual_covariant K K B B J sgn sgn orient orient nd nd hk hb pos
 intro i j
 exact (c30rTod6_reflection_matrix_reads_its_two_actual_normal_directions _ i j).symm.trans (congrArg (fun m:D4=>m i j) eq.symm)

theorem c30rTod6_the_actual_signed_invariant_form_has_no_mixed_slots_at_its_own_zero_normal_axis
 (B:Cov2)(p:E)(rp:Rr p=p)(eq:actualGraphFaceMetricPull B=B):c30rTod6ActualTensorIsSplit (B p):=by
 intro i j
 have v:=congrArg (fun t:Cov2=>t p i j) eq
 change Sg i*Sg j*B (actualGraphSpacetimeFaceReflect p) i j=B p i j at v
 simpa only [←actualFaceReflectLinear_reads_same,rp] using v

theorem c30rTod6_the_actual_block_form_kills_every_geometric_normal_against_every_angular_tangent
 (B:D4)(block:c30rTod6ActualTensorIsSplit B)(n t:E)(n2:n 2=0)(n3:n 3=0)(t0:t 0=0)(t1:t 1=0):
 chartB (fun _=>B) 0 n t=0:=by
 have k(i j:Ix4)(si:Sg i=(-1:ℝ))(sj:Sg j=1):B i j=0:=by
   have h:=block i j;rw [si,sj] at h;linarith
 rw [chartB_eval]
 simp [Fin.sum_univ_four,n2,n3,t0,t1,k 0 2 rfl rfl,k 0 3 rfl rfl,k 1 2 rfl rfl,k 1 3 rfl rfl]

private theorem physical_stationary_action_commutes_double_normal_reflection (κ:ℝ)(P:ℝ×Ω→Ω)(t:ℝ)(z:E):
 Rr (originalErnstTwoNormalAction κ P (t,z))=originalErnstTwoNormalAction κ P (t,Rr z):=by
 apply PiLp.ext;intro i
 fin_cases i <;> simp [actualFaceReflectLinear_slot,originalErnstTwoNormalAction,originalErnstAngularCoordinateLift,show Sg 0=(-1:ℝ) by rfl,show Sg 1=(-1:ℝ) by rfl,show Sg 2=(1:ℝ) by rfl,show Sg 3=(1:ℝ) by rfl,eAxis,axisRead]
 <;> ring

private theorem physical_generator_has_its_same_true_time_derivative (κ:ℝ)(P:ℝ×Ω→Ω)(x:E)(a:ContDiffAt ℝ ∞ P (0,(x 2,x 3))):
 HasDerivAt (fun t=>originalErnstTwoNormalAction κ P (t,x)) (genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P) x) 0:=by
 let B:=originalErnstTwoNormalAction κ P
 have h(k:Ix4):ContDiff ℝ ∞ (fun w:ℝ×E=>w.2 k):=(axisRead k).contDiff.comp contDiff_snd
 have ang:=a.comp (0,x) (contDiff_fst.prodMk ((h 2).prodMk (h 3))).contDiffAt
 have rv:ContDiff ℝ ∞ (fun w:ℝ×E=>κ*w.1):=contDiff_const.mul contDiff_fst
 have sm:ContDiffAt ℝ ∞ B (0,x):=((((((Real.contDiff_exp.comp rv).mul (h 0)).contDiffAt.smul contDiffAt_const).add
    (((Real.contDiff_exp.comp rv.neg).mul (h 1)).contDiffAt.smul contDiffAt_const)).add
    ((contDiffAt_fst.comp _ ang).smul contDiffAt_const)).add ((contDiffAt_snd.comp _ ang).smul contDiffAt_const))
 let path:ℝ→ℝ×E:=fun t=>(t,x)
 have path' : HasDerivAt path ((1,0):ℝ×E) 0:=(hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)
 exact (sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 path'

theorem c30rTod6_the_original_stationary_generator_is_even_as_a_vector_on_the_true_signed_mixed_room
 (κ:ℝ)(P:ℝ×Ω→Ω)(z:E)(st:ContDiffAt ℝ ∞ P (0,(z 2,z 3))):
 let V:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P)
 Rr (V z)=V (Rr z):=by
 intro V
 have st':ContDiffAt ℝ ∞ P (0,((Rr z) 2,(Rr z) 3)):=by
   simpa only [actualFaceReflectLinear_slot,show Sg 2=(1:ℝ) by rfl,show Sg 3=(1:ℝ) by rfl,one_mul] using st
 have h:=actualFaceReflectLinear.hasFDerivAt.comp_hasDerivAt 0 (physical_generator_has_its_same_true_time_derivative κ P z st)
 have e:(Rr ∘ fun t=>originalErnstTwoNormalAction κ P (t,z))=(fun t=>originalErnstTwoNormalAction κ P (t,Rr z)):=funext (fun t=>physical_stationary_action_commutes_double_normal_reflection κ P t z)
 rw [e] at h
 exact h.unique (physical_generator_has_its_same_true_time_derivative κ P (Rr z) st')

private theorem actual_reflect_unit (i:Ix4):Rr (eAxis i)=Sg i • eAxis i:=by
 apply PiLp.ext;intro j
 rw [actualFaceReflectLinear_slot]
 change Sg j*(eAxis i) j = Sg i*((eAxis i) j)
 by_cases e:j=i
 · rw [e]
 · simp [eAxis,e,Ne.symm e]

private theorem actual_reflected_bilinear_read (g:Cov2)(gi:actualGraphFaceMetricPull g=g)(z v w:E):
 chartB g (Rr z) (Rr v) (Rr w)=chartB g z v w:=by
 rw [chartB_eval,chartB_eval]
 apply Finset.sum_congr rfl; intro i _
 apply Finset.sum_congr rfl; intro j _
 have row:=congrArg (fun A:Cov2=>A z i j) gi
 change Sg i*Sg j*g (actualGraphSpacetimeFaceReflect z) i j=g z i j at row
 rw [←actualFaceReflectLinear_reads_same] at row
 rw [←row,actualFaceReflectLinear_slot,actualFaceReflectLinear_slot];ring

private theorem actual_stationary_one_form_has_the_true_signed_parity (g:Cov2)(V:E→E)
 (gi:actualGraphFaceMetricPull g=g)(z:E)(par:Rr (V z)=V (Rr z))(i:Ix4):
 Sg i * writtenKillingOne g V (Rr z) i=writtenKillingOne g V z i:=by
 have r:=actual_reflected_bilinear_read g gi z (V z) (eAxis i)
 rw [par,actual_reflect_unit] at r
 simpa only [writtenKillingOne,map_smul,smul_eq_mul] using r

theorem c30rTod6_the_genuine_Komar_two_form_has_no_mixed_slots_at_the_virtual_or_actual_center
 (g:Cov2)(V:E→E)(U:Set E)(uo:IsOpen U)(p:E)(up:p∈U)(fix:Rr p=p)
 (gi:actualGraphFaceMetricPull g=g)(par:∀z∈U,Rr (V z)=V (Rr z))
 (gs:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U)(vs:ContDiffOn ℝ ∞ V U):
 c30rTod6ActualTensorIsSplit (writtenKillingTwo g V p):=by
 let W:=writtenKillingOne g V
 have smooth(j:Ix4):DifferentiableAt ℝ (fun z=>W z j) p:=by
   have d:=(((actual_chartMetricCLM_smooth g U gs) p up).contDiffAt (uo.mem_nhds up)).clm_apply ((vs p up).contDiffAt (uo.mem_nhds up))
   exact (d.clm_apply (contDiffAt_const (c:=eAxis j))).differentiableAt (by simp)
 have step(i j:Ix4):Sg i*Sg j*chartPartial (fun z=>W z j) p i=chartPartial (fun z=>W z j) p i:=by
   let f:=fun z:E=>W z j
   have fs:DifferentiableAt ℝ f (Rr p):=by rw [fix];exact smooth j
   have ev:(fun z=>Sg j • f (Rr z))=ᶠ[𝓝 p] f:=by
     filter_upwards [uo.mem_nhds up] with z oz
     exact actual_stationary_one_form_has_the_true_signed_parity g V gi z (par z oz) j
   have h:=((fs.hasFDerivAt.comp p actualFaceReflectLinear.hasFDerivAt).const_smul (Sg j)).fderiv
   have d:(Sg j) • ((fderiv ℝ f (Rr p)).comp Rr)=fderiv ℝ f p:=h.symm.trans ev.fderiv_eq
   have value:=congrArg (fun a:E→L[ℝ]ℝ=>a (eAxis i)) d
   change Sg j * (fderiv ℝ f (Rr p) (Rr (eAxis i)))=(fderiv ℝ f p) (eAxis i) at value
   rw [fix,actual_reflect_unit,map_smul,smul_eq_mul] at value
   change Sg i*Sg j*((fderiv ℝ f p) (eAxis i))=(fderiv ℝ f p) (eAxis i)
   calc Sg i*Sg j*((fderiv ℝ f p) (eAxis i)) = Sg j*(Sg i*((fderiv ℝ f p) (eAxis i))) := by ring
        _ = (fderiv ℝ f p) (eAxis i) := value
 intro i j
 change Sg i*Sg j*(chartPartial (fun z=>W z j) p i-chartPartial (fun z=>W z i) p j)=(chartPartial (fun z=>W z j) p i-chartPartial (fun z=>W z i) p j)
 rw [mul_sub,step i j,mul_comm (Sg i) (Sg j),step j i]

def c30rTod6PhysicalEndMixedRows (g F K:Cov2)(p:E):Prop:=
 ∀sgn:ℝ,sgn=1∨sgn= -1→∀n t:E,n 2=0→n 3=0→t 0=0→t 1=0→
 chartB F p n t=0 ∧ chartB (writtenFixedHodge g F sgn) p n t=0 ∧
 chartB K p n t=0 ∧ chartB (writtenFixedHodge g K sgn) p n t=0


theorem c30rTod6_all_four_measured_forms_kill_the_two_normal_directions_against_every_angular_tangent
 (g F K:Cov2)(p:E)(nd:(g p).det<0)(gs:c30rTod6ActualTensorIsSplit (g p))
 (fs:c30rTod6ActualTensorIsSplit (F p))(ks:c30rTod6ActualTensorIsSplit (K p)):
 c30rTod6PhysicalEndMixedRows g F K p:=by
 intro s hs n t n2 n3 t0 t1
 have van(C:Cov2)(h:c30rTod6ActualTensorIsSplit (C p)):chartB C p n t=0:=
   c30rTod6_the_actual_block_form_kills_every_geometric_normal_against_every_angular_tangent (C p) h n t n2 n3 t0 t1
 have dual(C:Cov2)(h:c30rTod6ActualTensorIsSplit (C p)):c30rTod6ActualTensorIsSplit (writtenFixedHodge g C s p):=by
   rw [writtenFixedHodge_eq_physical]
   exact c30rTod6_split_hodge_of_the_original_genuine_measured_metric (g p) (C p) s hs nd gs h
 exact ⟨van F fs,van _ (dual F fs),van K ks,van _ (dual K ks)⟩

variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

/-- The angular foot may be omitted from the original spacetime. All four zero
rows are traces of its physical positive Rindler wedge, never tensors at an
invented point of M. The Komar form differentiates the same original H.T. -/
theorem c30rTod6_the_original_positive_wedge_of_an_actual_mixed_finite_end_supplies_four_electromagnetic_and_Komar_mixed_zero_rows_even_at_its_omitted_angular_foot
 (H:ClassificationInput (M:=M) (S:=S))(Y:Ω×C→M)(κ η T a d:ℝ)(ep:0<η)(gt:1<a)(dp:0<d)
 (Φ:ℝ×C→C)(fc:Continuous Φ)(id₀:∀y,Φ (0,y)=y)
 (act:∀q∈truePositiveNormalSquare η,∀s:ℝ,
    (Real.exp (κ*s)*q.1,Real.exp (-(κ*s))*q.2)∈truePositiveNormalSquare η→∀y,
    Y ((Real.exp (κ*s)*q.1,Real.exp (-(κ*s))*q.2),Φ (s,y))=H.flow.eval s (Y (q,y)))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i)
 (ret:∀q∈truePositiveNormalSquare d,(a*q.1,q.2/a)∈truePositiveNormalSquare d→∀y,
    H.flow.eval T (Y (q,y))=Y ((a*q.1,q.2/a),y)):
 let P:=fun w:ℝ×Ω=>A.θ (Φ (w.1,A.θ.symm w.2))
 let V:=genuineMaterialActionGenerator (originalErnstTwoNormalAction κ P)
 let p:=c30rTod5LiftArmScreen (A.θ i)
 let g:=originalFiniteFaceSymmetricRecord (actualFaceNullBlendedMetric A.g)
 let F:=originalFiniteFaceAlternatingRecord (actualFaceNullBlendedMetric A.f)
 ∃O:Opens E,p∈O ∧ (O:Set E)⊆A.O ∧
 c30rTod6PhysicalEndMixedRows g F (writtenKillingTwo g V) p ∧
 (∀z∈O,(g z).det<0) ∧ (∀k l,ContDiffOn ℝ ∞ (fun z=>g z k l) O ∧ ContDiffOn ℝ ∞ (fun z=>F z k l) O) ∧
 ContDiffOn ℝ ∞ V O ∧
 ∀z∈O,0<z 0→0<z 1→ A.X z∈H.outside ∧
 g z=restMassActualNativeSpacetimeTensorPull A.X H.g z ∧
 F z=restMassActualNativeSpacetimeTensorPull A.X H.F z ∧ mfderiv STModel STModel A.X z (V z)=H.T (A.X z) ∧
 writtenKillingTwo g V z=restMassActualNativeSpacetimeTensorPull A.X (actualExteriorOne (fun q=>H.g q (H.T q))) z:=by
 classical
 intro P V p g F
 obtain ⟨U,pu,au,_,sm,_,inv,lor,_,pos,_⟩:=
   the_original_physical_corner_admits_a_single_signed_lorentzian_electromagnetic_room_with_the_literal_metric_and_alternating_two_form_on_its_own_exterior_and_true_reflected_side H Y κ T a d gt dp i A ret
 obtain ⟨B,bo,pb,_,st,vs,gen⟩:=
   the_very_same_actual_positive_double_normal_patch_produces_its_signed_original_Killing_vector_with_its_two_genuine_normal_boosts_and_native_angular_time_derivative H Y κ η ep Φ fc id₀ act i A
 let O:Opens E:= U ⊓ ⟨B,bo⟩
 have po:p∈O:=⟨pu,pb⟩
 have lu:(O:Set E)⊆U:=fun _ hz=>hz.1
 have rb:(O:Set E)⊆B:=fun _ hz=>hz.2
 have pr:Rr p=p:=by
   have z:=A.origin p (A.foot i A.center)
   apply PiLp.ext;intro j
   fin_cases j <;> simp [actualFaceReflectLinear_slot,show Sg 0=(-1:ℝ) by rfl,show Sg 1=(-1:ℝ) by rfl,show Sg 2=(1:ℝ) by rfl,show Sg 3=(1:ℝ) by rfl,z.1,z.2]
 have gs(k l:Ix4):ContDiffOn ℝ ∞ (fun z=>g z k l) O:=(sm k l).1.mono lu
 have vsm:ContDiffOn ℝ ∞ V O:=vs.mono rb
 have kp:=c30rTod6_the_genuine_Komar_two_form_has_no_mixed_slots_at_the_virtual_or_actual_center
    g V O O.isOpen p po pr inv.1
    (fun z hz=>c30rTod6_the_original_stationary_generator_is_even_as_a_vector_on_the_true_signed_mixed_room κ P z (st z (rb hz))) gs vsm
 have four:=c30rTod6_all_four_measured_forms_kill_the_two_normal_directions_against_every_angular_tangent g F (writtenKillingTwo g V) p (lor p pu).1
   (c30rTod6_the_actual_signed_invariant_form_has_no_mixed_slots_at_its_own_zero_normal_axis g p pr inv.1)
   (c30rTod6_the_actual_signed_invariant_form_has_no_mixed_slots_at_its_own_zero_normal_axis F p pr inv.2) kp
 let D:Set E:=(O:Set E)∩{z|0<z 0 ∧ 0<z 1}
 have od:IsOpen D:=O.isOpen.inter ((isOpen_lt continuous_const (axisRead 0).continuous).inter (isOpen_lt continuous_const (axisRead 1).continuous))
 have du:D⊆O:=fun _ hz=>hz.1
 have js:ContMDiffOn STModel STModel ∞ A.X D:=fun z hz=>((A.positive_room z (au (lu hz.1)) hz.2.1 hz.2.2).1.1).contMDiffWithinAt
 have phys:=the_genuine_original_Komar_form_on_a_signed_or_completed_end_is_the_actual_exterior_derivative_of_its_own_written_stationary_covector_on_every_true_positive_point H A.X D od js g V
   (fun k l=>(gs k l).mono du) (vsm.mono du)
   (fun z hz=>(pos z (lu hz.1) hz.2.1 hz.2.2).2.2.1) (fun z hz=>gen z (rb hz.1) hz.2.1 hz.2.2)
 refine ⟨O,po,lu.trans au,four,fun z hz=>(lor z (lu hz)).1,fun k l=>⟨gs k l,(sm k l).2.mono lu⟩,vsm,?_⟩
 intro z hz h0 h1
 obtain ⟨out,_,met,em⟩:=pos z (lu hz) h0 h1
 exact ⟨out,met,em,gen z (rb hz) h0 h1,phys ⟨hz,h0,h1⟩⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_positive_wedge_of_an_actual_mixed_finite_end_supplies_four_electromagnetic_and_Komar_mixed_zero_rows_even_at_its_omitted_angular_foot
