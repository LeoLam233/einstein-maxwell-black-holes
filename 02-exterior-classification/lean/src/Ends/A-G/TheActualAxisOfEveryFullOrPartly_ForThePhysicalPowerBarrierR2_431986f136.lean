import C30RSeatEndsTheGenuineTwoNormalHorizonAxisGivesItsStaticRadialAndAngularBarrierCoefficientsAndActualCompactJetMarginsDirectlyFromItsSignedFourDimensionalFieldR2
import C30RSeatEndsBothKindsOfTheOriginalMixedRindlerEndPayTheUniformFirstDerivativeErrorOfTheirActualNonlinearADMSwitchAgainstTheParameterizedCapAtItsMovingPhysicalAngleBeforeAnyGlobalCoreBoundR6
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

theorem the_true_signed_axis_of_each_wholly_or_partly_attained_original_receiver_pays_the_smooth_compact_radial_and_angular_block_for_its_power_barrier_without_any_positivity_assumption_on_a_new_metric
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Q.a)(qb:adm.magnetic=Q.b)(qψ:adm.twist=Q.ψ)
 (G:Ω×C→M)(κ η:ℝ)(ep:0<η)(F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
     G ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (G (p,y)))
 (A:∀i:C,OriginalCountedPhysicalRindlerPatch H G κ i)(R:∀i,OriginalCountedSignedSharpRindlerRoom Q adm (A i))
 (U:∀i,OriginalLiteralSignedRindlerPotentialRoom adm (A i))(tr:C→ℝ×ℝ×ℝ)
 (trueRead:∀i,∀y∈(U i).near,let q:=c30rTod5LiftArmScreen ((A i).θ y);tr y=((U i).E₀ q,(U i).B₀ q,(U i).Ψ₀ q))
 (i:C)
 (T:Set Ω)
 (admit:∀x∈T,x∈(A i).θ.target ∧ (A i).θ.symm x∈(A i).near ∧ (A i).θ.symm x∈(R i).near)
 (charts:∀x∈T,let y:=(A i).θ.symm x;DifferentiableAt ℝ ((A y).θ∘(A i).θ.symm) x)
 (reverse:∀x∈T,let y:=(A i).θ.symm x;DifferentiableAt ℝ ((A i).θ∘(A y).θ.symm) ((A y).θ y))
 
 (motion:∀x∈T,let y:=(A i).θ.symm x;DifferentiableAt ℝ (fun t:ℝ=>(A i).θ (F (t,y))) 0):
 let γ:=c30rTod5GenuineMixedLimitingAngularGram (A i).g
 let V:=fun x:Ω=>deriv (fun t:ℝ=>(A i).θ (F (t,(A i).θ.symm x))) 0
 let C₀:=fun (s:ℝ)(x:Ω)(k l:Ix4)=>
   let u:=eAxis k;let w:=eAxis l;let y:=(A i).θ.symm x
   actualAngularCapCanonicalFactor s (γ x (V x) (V x)) (tr y).1 (tr y).2.1 (tr y).2.2 *
    ((u 0*w 1+u 1*w 0)/2+c30rTod5NativeSharpEndScreen (γ x) (V x) (actualAngularCapJitter s) (u 2,u 3) (w 2,w 3))

 let lift:=c30rTod5LiftArmScreen
 let signed:=fun (s:ℝ)(x:Ω)=>(R i).g s (lift x)
 (∀s∈Icc (0:ℝ) 1,∀x∈T,ContDiffAt ℝ ∞ (fun u:ℝ×Ω=>signed u.1 u.2) (s,x)) ∧
 (∀s∈Icc (0:ℝ) 1,∀x∈T,0<signed s x 0 1 ∧ 0<(actualRindlerAngularBlock (signed s x)).det ∧
    (actualRindlerAngularBlock (signed s x)).transpose=actualRindlerAngularBlock (signed s x)) ∧
 (∀s∈Icc (0:ℝ) 1,∀x∈T,signed s x=C₀ s x):=by
 intro γ V C₀ lift signed
 let S':=c30rTod5LiftArmScreen
 let f:=fun x:Ω=>(A i).θ.symm x
 let t:=fun x:Ω=>tr (f x)
 have onAxis(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(x:Ω)(hx:x∈T):(R i).g s (S' x)=C₀ s x:=by
    let y:=(A i).θ.symm x
    obtain ⟨tar,ar,sr⟩:=admit x hx
    have xy:(A i).θ y=x:=(A i).θ.right_inv tar
    have actD:DifferentiableAt ℝ ((A y).θ∘(A i).θ.symm) ((A i).θ y):=xy.symm ▸ charts x hx
    have got:=in_the_actual_receiving_angle_the_whole_transformed_mixed_corner_on_every_mark_is_exactly_the_two_normal_block_plus_the_canonical_rank_one_cap_of_its_own_raw_screen_and_its_own_stationary_velocity H adm Q qa qb qψ G κ η ep F fc id₀ act A R U tr trueRead i y sr actD ar (motion x hx) s hs
    ext k l
    simpa only [xy,chartB_axes] using got (eAxis k) (eAxis l)

 have angle(x:Ω)(hx:x∈T):(∀u v,γ x u v=γ x v u) ∧ ∀u,u≠0→0<γ x u u:=by
   let y:=f x
   obtain ⟨xt,ay,_⟩:=admit x hx
   have eq:(A i).θ y=x:=(A i).θ.right_inv xt
   have ds:DifferentiableAt ℝ ((A y).θ∘(A i).θ.symm) ((A i).θ y):=eq.symm ▸ charts x hx
   have w:=the_original_signed_rindler_screen_is_strictly_positive_at_every_physical_mark_in_each_genuine_receiving_chart H G κ (A i) (A y) ay ds (reverse x hx)
   rw [eq] at w;exact w

 have live(x:Ω)(hx:x∈T):S' x∈(R i).O:=by
    obtain ⟨tar,_,own⟩:=admit x hx
    have foot: S' x∈(R i).K:=by simpa only [S',f,(A i).θ.right_inv tar] using (R i).cast_foot (f x) own
    simpa only [zero_smul,add_zero] using (R i).inside _ foot 0 ⟨le_rfl,(R i).pos.le⟩
 have ls:ContDiff ℝ ∞ S':=contDiff_fst.smul contDiff_const |>.add (contDiff_snd.smul contDiff_const)
 have smooth(s)(hs:s∈Icc (0:ℝ) 1)(x)(hx:x∈T):ContDiffAt ℝ ∞ (fun w:ℝ×Ω=>signed w.1 w.2) (s,x):=by
    have φ:ContDiff ℝ ∞ (fun w:ℝ×Ω=>(w.1,S' w.2)):=contDiff_fst.prodMk (ls.comp contDiff_snd)
    apply contDiffAt_pi.mpr;intro k;apply contDiffAt_pi.mpr;intro j
    exact ((R i).signed s hs _ (live x hx) k j).comp (f:=fun w:ℝ×Ω=>(w.1,S' w.2)) (s,x) φ.contDiffAt
 refine ⟨smooth,?_,onAxis⟩
 intro s hs x hx
 obtain ⟨sy,po⟩:=angle x hx
 let L:=actualAngularCapCanonicalFactor s (γ x (V x) (V x)) (t x).1 (t x).2.1 (t x).2.2
 let l:=actualAngularCapJitter s
 let B:=L • c30rTod5NativeSharpEndScreen (γ x) (V x) l
 have lp:0≤l:=div_nonneg (sub_nonneg.mpr hs.2) (by linarith only [hs.1])
 have good:=the_same_true_Ernst_trace_triple_and_positive_angular_metric_determine_the_whole_smooth_parameter_dependent_inner_cap_with_its_original_value_at_parameter_one
       (univ:Set ℝ) (fun _=>s) (fun _=>1) (fun _=>(t x).1) (fun _=>(t x).2.1) (fun _=>(t x).2.2)
       (fun _=>γ x) (fun _=>V x) contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const (fun _ _=>hs)
       (fun _ _=>⟨zero_lt_one,sy,po⟩)
 have pos:0<L:=(good.2.2.1 0 (mem_univ _)).1
 obtain ⟨_,bs,_,bp⟩:=c30rTod5_the_original_positive_screen_pays_its_strict_projective_lower_bound_and_its_actual_symmetry (γ x) sy po (V x) l lp
 have sym(a b:Ω):B a b=B b a:=congrArg (fun z:ℝ=>L*z) (bs a b)
 have bpos(a:Ω)(ha:a≠0):0<B a a:=mul_pos pos (bp a ha)
 have det:=c30rTod5_the_actual_positive_angular_screen_has_its_true_nonzero_two_by_two_determinant B sym bpos
 have data:signed s x=C₀ s x:=onAxis s hs x hx
 rw [data]
 let e₀:Ω:=(1,0);let e₁:Ω:=(0,1)
 have zz:((0,0):Ω)=0:=rfl
 have top:C₀ s x 0 1=L/2:=by simp [C₀,eAxis,zz,L,f,t] <;>ring
 have mat:actualRindlerAngularBlock (C₀ s x)=!![B e₀ e₀,B e₀ e₁;B e₁ e₀,B e₁ e₁]:=by
    ext a b;fin_cases a <;>fin_cases b <;>
      simp [actualRindlerAngularBlock,C₀,eAxis,zz,L,B,f,t,l,e₀,e₁,_root_.smul_apply,smul_eq_mul]
 rw [top,mat];refine ⟨half_pos pos,?_,?_⟩
 · rw [Matrix.det_fin_two];exact det
 · ext a b;fin_cases a <;>fin_cases b <;>first | rfl | exact sym _ _
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_signed_axis_of_each_wholly_or_partly_attained_original_receiver_pays_the_smooth_compact_radial_and_angular_block_for_its_power_barrier_without_any_positivity_assumption_on_a_new_metric
