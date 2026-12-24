import C30RSeatEndsTheActualThreeCanonicalPotentialTracesAndTheSamePhysicalAngularScreenProduceTheSmoothPositiveParameterizedInnerCapAndReturnTheUnchangedCapAtOneR3
import C30RTod5EachGenuineIntrinsicCapIsometrySuppliesTheSamePhysicalLapseAndDensitizedAngularFluxInAnyOfItsActualReceivingAnglesR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix ContinuousLinearMap Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
local notation "Ω" => ℝ×ℝ
local notation "Form" => Ω→L[ℝ]Ω→L[ℝ]ℝ

private theorem trueMarkedAngleTimeDerivative6 (φ:ℝ×Ω→Ω)(z:Ω)(h:DifferentiableAt ℝ φ (0,z)):
 HasDerivAt (fun t:ℝ=>φ (t,z)) (c30rTod5NativeWrittenAngularVelocity φ z) 0:=by
 have idr:HasDerivAt (fun t:ℝ=>(t,z)) ((1,0):ℝ×Ω) 0:=
   (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z)
 exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 idr rfl

private theorem trueMarkedAngularRankRead6 (s c:ℝ)(g:Form)(Y v w:Ω):
 (c • c30rTod5NativeSharpEndScreen g Y (actualAngularCapJitter s) : Form) v w=
 c*(g v w-c30rTod5NativeEndRankCoefficient (actualAngularCapJitter s) (g Y Y)*(g Y v*g Y w)):=by
 simp only [c30rTod5NativeSharpEndScreen,ContinuousLinearMap.sub_apply,
   ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]

/-- Take the actual original angular motion through this same recorded chart.
The scaled Rindler cap's normal factor and angular mass flux obey the two
identities used in the rounded barrier, also where its generator vanishes.
Only the original metric, its angular motion and three original stationary
traces are transported. Invariance of the deformed metric is derived here. -/
theorem c30rTod6_the_same_original_finite_angular_isometry_and_its_actual_three_stationary_Ernst_traces_pay_the_true_normal_factor_and_area_current_cancellations_for_every_deformed_Rindler_power_barrier
 (O:Set Ω)(op:IsOpen O)(z:Ω)(oz:z∈O)(τ:ℝ)(τ₀:0<τ)(s:ℝ)(hs:s∈Icc (0:ℝ) 1)
 (φ:ℝ×Ω→Ω)(φC:ContDiffOn ℝ ∞ φ (Ioo (-τ) τ ×ˢ O))
 (Γ a b ψ:Ω→ℝ)(g:Ω→Form)
 (gC:ContDiffOn ℝ ∞ g O)(ΓC:ContDiffOn ℝ ∞ Γ O)(aC:ContDiffOn ℝ ∞ a O)
 (bC:ContDiffOn ℝ ∞ b O)(ψC:ContDiffOn ℝ ∞ ψ O)
 (pos:∀y∈O,0<Γ y ∧ (∀v w,g y v w=g y w v) ∧ ∀v,v≠0→0<g y v v)
 (at₀:∀y∈O,φ (0,y)=y)
 (act:∀ᶠ t:ℝ in 𝓝 0,(fun r:ℝ=>φ (t,φ (r,z)))=ᶠ[𝓝 0](fun r=>φ (r,φ (t,z))))
 (orig:∀ᶠ t:ℝ in 𝓝 0,(∀v w:Ω,g (φ (t,z)) (fderiv ℝ φ (t,z) (0,v)) (fderiv ℝ φ (t,z) (0,w))=g z v w) ∧
   Γ (φ (t,z))=Γ z ∧ a (φ (t,z))=a z ∧ b (φ (t,z))=b z ∧ ψ (φ (t,z))=ψ z):
 let Y:=c30rTod5NativeWrittenAngularVelocity φ
 let q:=fun y=>g y (Y y) (Y y)
 let c:=fun y=>actualAngularCapCanonicalFactor s (q y) (a y) (b y) (ψ y)
 let Γs:=fun y=>c y*Γ y
 let G:=fun y=>c y • c30rTod5NativeSharpEndScreen (g y) (Y y) (actualAngularCapJitter s)
 0<Γs z ∧ 0<(c30rTod5WrittenSymmetricPlaneGram G z).det ∧
 DifferentiableAt ℝ Γs z ∧ DifferentiableAt ℝ (fun y=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram G y).det) z ∧
 DifferentiableAt ℝ Y z ∧ fderiv ℝ Γs z (Y z)=0 ∧
 c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram G y).det • Y y) z=0:=by
 intro Y q c Γs G
 have bo:IsOpen (Ioo (-τ) τ ×ˢ O):=isOpen_Ioo.prod op
 have ti:(0:ℝ)∈Ioo (-τ) τ:=⟨neg_neg_of_pos τ₀,τ₀⟩
 have phiy(y:Ω)(uy:y∈O):ContDiffAt ℝ ∞ φ (0,y):=(φC _ ⟨ti,uy⟩).contDiffAt (bo.mem_nhds ⟨ti,uy⟩)
 let K:Ω→L[ℝ](ℝ×Ω):=(0:Ω→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Ω)
 let ev:((ℝ×Ω)→L[ℝ]Ω)→L[ℝ]Ω:=ContinuousLinearMap.apply ℝ Ω ((1:ℝ),(0:Ω))
 have vC:ContDiffOn ℝ ∞ Y O:=by
   intro y uy
   have dg:ContDiffAt ℝ ∞ (fderiv ℝ φ) (0,y):=(phiy y uy).fderiv_right (by simp [minSmoothness])
   exact (ev.contDiff.contDiffAt.comp y (dg.comp y K.contDiff.contDiffAt)).contDiffWithinAt
 have original:=the_same_true_Ernst_trace_triple_and_positive_angular_metric_determine_the_whole_smooth_parameter_dependent_inner_cap_with_its_original_value_at_parameter_one
       O (fun _=>s) Γ a b ψ g Y contDiffOn_const ΓC aC bC ψC gC vC (fun _ _=>hs) pos
 have ca:ContDiffAt ℝ ∞ Γs z:=(original.1 z oz).contDiffAt (op.mem_nhds oz)
 have cg:ContDiffAt ℝ ∞ G z:=(original.2.1 z oz).contDiffAt (op.mem_nhds oz)
 have old:=original.2.2.1 z oz
 have gd:DifferentiableAt ℝ G z:=cg.differentiableAt (by simp)
 have dp:0<(c30rTod5WrittenSymmetricPlaneGram G z).det:=
   c30rTod5_the_true_positive_angular_bilinear_form_pays_its_own_two_axis_determinant (G z) old.2.2.1 old.2.2.2
 have cd:DifferentiableAt ℝ (fun y=>(c30rTod5WrittenSymmetricPlaneGram G y).det) z:=by
   have d(v w:Ω):DifferentiableAt ℝ (fun y=>G y v w) z:=(gd.clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)
   apply DifferentiableAt.congr_of_eventuallyEq (((d (1,0) (1,0)).mul (d (0,1) (0,1))).sub ((d (1,0) (0,1)).mul (d (1,0) (0,1))))
   exact Eventually.of_forall (fun y=>by simp [c30rTod5WrittenSymmetricPlaneGram,Matrix.det_fin_two])
 have pid:(fun y=>φ (0,y))=ᶠ[𝓝 z] id:=by
   filter_upwards [op.mem_nhds oz] with y uy;exact at₀ y uy
 have moved:∀ᶠ t:ℝ in 𝓝 0,φ (t,z)∈O:=by
   have h:ContinuousAt (fun t:ℝ=>φ (t,z)) 0:=(trueMarkedAngleTimeDerivative6 φ z ((phiy z oz).differentiableAt (by simp))).continuousAt
   exact h (op.mem_nhds (show φ (0,z)∈O by rw [at₀ z oz];exact oz))
 have side:∀ᶠ t:ℝ in 𝓝 0,DifferentiableAt ℝ φ (t,z):=by
   filter_upwards [isOpen_Ioo.mem_nhds ti] with t ht
   exact ((φC _ ⟨ht,oz⟩).contDiffAt (bo.mem_nhds ⟨ht,oz⟩)).differentiableAt (by simp)
 have columns:∀ᶠ t:ℝ in 𝓝 0,
     fderiv ℝ φ (t,z) (0,Y z)=Y (φ (t,z)):=by
   filter_upwards [moved,side,act] with t m dif comm
   have zt:=trueMarkedAngleTimeDerivative6 φ z ((phiy z oz).differentiableAt (by simp))
   have ct:HasDerivAt (fun r:ℝ=>(t,φ (r,z))) ((0,Y z):ℝ×Ω) 0:=(hasDerivAt_const (0:ℝ) t).prodMk zt
   have ht:HasDerivAt (fun r:ℝ=>φ (t,φ (r,z))) (fderiv ℝ φ (t,z) (0,Y z)) 0:=
     dif.hasFDerivAt.comp_hasDerivAt_of_eq 0 ct (by rw [at₀ z oz])
   have mv:=trueMarkedAngleTimeDerivative6 φ (φ (t,z)) ((phiy _ m).differentiableAt (by simp))
   exact ht.unique (mv.congr_of_eventuallyEq comm)
 have invariants:∀ᶠ t:ℝ in 𝓝 0,
   Γs (φ (t,z))=Γs z ∧ ∀v w:Ω,G (φ (t,z)) (fderiv ℝ φ (t,z) (0,v)) (fderiv ℝ φ (t,z) (0,w))=G z v w:=by
   filter_upwards [orig,columns] with t ⟨met,rad,ae,be,we⟩ cy
   have qe:q (φ (t,z))=q z:=by
     change g _ (Y _) (Y _)=g z (Y z) (Y z)
     rw [←cy];exact met _ _
   have ce:c (φ (t,z))=c z:=by dsimp only [c];rw [qe,ae,be,we]
   refine ⟨by change c _*Γ _=c z*Γ z;rw [ce,rad],?_⟩
   intro v w
   change (c (φ (t,z)) • c30rTod5NativeSharpEndScreen (g (φ (t,z))) (Y (φ (t,z))) (actualAngularCapJitter s) : Form) _ _ = _
   rw [trueMarkedAngularRankRead6]
   change _=(c z • c30rTod5NativeSharpEndScreen (g z) (Y z) (actualAngularCapJitter s) : Form) v w
   rw [trueMarkedAngularRankRead6,ce,←cy]
   simp only [met]
 have out:=c30rTod5_the_original_joint_angular_motion_gives_its_own_lapse_constancy_and_true_densitized_divergence
   φ G Γs z ((phiy z oz).of_le (by simp)) gd (ca.differentiableAt (by simp)) pid old.2.2.1 dp
   (fun v w=>invariants.mono (fun _ t=>t.2 v w)) (invariants.mono (fun _ t=>t.1))
 exact ⟨old.2.1,dp,ca.differentiableAt (by simp),cd.sqrt dp.ne',out⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_original_finite_angular_isometry_and_its_actual_three_stationary_Ernst_traces_pay_the_true_normal_factor_and_area_current_cancellations_for_every_deformed_Rindler_power_barrier
