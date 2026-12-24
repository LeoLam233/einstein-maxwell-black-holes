import TOD4_GRAPH_APPENDIX_ACTUAL_NONLINEAR_ALL_WORD_WEAK_AFFINE_R3
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_SMOOTH_TILTED_FLUX_AND_TIME_SOURCE_RECOVER_THEIR_ORIGINAL_POINTWISE_LAW_R2
import C30RTod6TheTrueNonstationaryCommutedSourceAtEveryFixedWordKeepsOneHolderPriceOnTheWholeFamilyOfPhysicalGraphJets
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "J" => ActualGraphFullJet
open ActualGraphFullJetExpr

/-- No frozen source: this is the literal differentiated weak equation of
the smooth physical roof on its true open chart, in nondivergence form. -/
theorem c30rTod6_every_nonempty_coordinate_word_of_the_original_smooth_quasilinear_graph_satisfies_the_same_principal_equation_with_its_own_nonstationary_commuted_source
 (Ω:Opens V)(O:Set J)(op:IsOpen O)(F:Ix3→J→ℝ)(G:J→ℝ)(u:V→ℝ)(I:List Ix3)(ne:I≠[])
 (uc:ContDiffOn ℝ ∞ u Ω)(maps:MapsTo (actualGraphFullJetDisplay u) Ω O)
 (fs:∀i,ContDiffOn ℝ ∞ (F i) O)(gs:ContDiffOn ℝ ∞ G O)
 (weak:∀φ:V→ℝ,SmoothLocalTest Ω φ→(∫x,stationaryGraphWeakIntegrand
   (fun y i=>F i (actualGraphFullJetDisplay u y)) (G∘actualGraphFullJetDisplay u) φ x)=0):
 let A:=actualGraphJetLeadingMatrix F (actualGraphFullJetDisplay u)
 let v:=actualGraphIteratedAxisDerivative I u
 EqOn (actualNewtonMatrixContraction A (graphCoreHessian v)) ((commutedAffineSource F G I).eval u) Ω:=by
 intro A v
 let X:=actualGraphFullJetDisplay u
 let C:=fun i=>(lower (F i) I).eval u
 let S:=(wordFull G I).eval u
 have uI:ContDiffOn ℝ ((I.length:WithTop ENat)+1) u Ω:=uc.of_le (by simp)
 have vm:ContDiffOn ℝ 2 v Ω:=actualGraph_original_axis_word_regular Ω I u 2 (uc.of_le (by simp))
 have mX:ContDiffOn ℝ ∞ X Ω:=actualGraph_full_jet_local_regular Ω Ω.isOpen u ∞ (by simpa using uc)
 have xC:ContDiffOn ℝ 1 X Ω:=mX.of_le (by simp)
 have ac(i j:Ix3):ContDiffOn ℝ 1 (fun y=>A y i j) Ω:=
   (((partial_smooth (F i) (0,0,endUnitAxis j) O op (fs i)).of_le (by simp)).comp xC maps)
 have cc(i:Ix3):ContDiffOn ℝ 1 (C i) Ω:= (lower (F i) I).eval_regular Ω O I.length 1 u
   (lower_order (F i) I ne) maps uI xC (lower_smooth (F i) I O op (fs i))
 have sre:EqOn S (actualGraphIteratedAxisDerivative I (G∘X)) Ω:=wordFull_eval G I ne Ω O op u maps uI gs
 have rc(i:Ix3):ContDiffOn ℝ 1 (actualGraphOriginalAffineRow A C v i) Ω:=by
   have eq:EqOn (actualGraphOriginalAffineRow A C v i) (actualGraphIteratedAxisDerivative I (F i∘X)) Ω:=by
     intro x hx;exact (wordFull_reads_affine (F i) I u x).symm.trans (wordFull_eval (F i) I ne Ω O op u maps uI (fs i) hx)
   exact (actualGraph_original_axis_word_regular Ω I _ 1 (((fs i).comp mX maps).of_le (by simp))).congr eq
 have sc:ContinuousOn S Ω:=(actualGraph_original_axis_word_regular Ω I _ 0 ((gs.comp mX maps).of_le (by simp))).continuousOn.congr sre
 have point:=actualGraph_written_nonstationary_weak_current_reads_its_own_continuous_pointwise_divergence Ω
   (actualGraphOriginalAffineRow A C v) S rc sc
   (fun φ hp=>(actualGraph_original_nonlinear_all_word_weak_affine Ω O op F G u I ne uI maps fs gs weak φ hp).2)
 intro x hx
 have xN:=Ω.isOpen.mem_nhds hx
 have vc:=vm.contDiffAt xN
 have row(i:Ix3):chartDirectional (endUnitAxis i) (actualGraphOriginalAffineRow A C v i) x =
   (∑j:Ix3,A x i j * graphCoreHessian v x i j) +
   ((∑j:Ix3,chartDirectional (endUnitAxis i) (fun y=>A y i j) x * actualGraphAxisDerivative j v x) +
      chartDirectional (endUnitAxis i) (C i) x):=by
   change actualGraphAxisDerivative i (actualGraphOriginalAffineRow A C v i) x=_
   rw [actualGraph_affine_same_row_derivative A C v x i i vc
         (fun j=>((ac i j).contDiffAt xN).differentiableAt one_ne_zero)
         (((cc i).contDiffAt xN).differentiableAt one_ne_zero)]
   have hh(j:Ix3):actualGraphAxisDerivative j (actualGraphAxisDerivative i v) x=graphCoreHessian v x i j:=
     actualGraph_C2_actual_axes_commute v x vc i j
   simp only [actualGraphOriginalAffineRow]
   simp_rw [hh]
   unfold actualGraphAxisDerivative
   ring
 have p:=point x hx
 simp_rw [row] at p
 rw [Finset.sum_add_distrib] at p
 have srcEq: (commutedAffineSource F G I).eval u x =
     S x+actualGraphAffineSlopeSource A C (fun j=>actualGraphAxisDerivative j v) x:=
   (commutedAffineSource_eval F G I ne Ω O op u maps uI fs gs hx).trans
     (congrArg (fun a:ℝ=>a+actualGraphAffineSlopeSource A C (fun j=>actualGraphAxisDerivative j v) x) (sre hx).symm)
 refine Eq.trans ?_ srcEq.symm
 change (∑i:Ix3,∑j:Ix3,A x i j*graphCoreHessian v x i j)=S x+actualGraphAffineSlopeSource A C (fun j=>actualGraphAxisDerivative j v) x
 unfold actualGraphAffineSlopeSource
 linarith only [p]

/-- A quantitative induction step on actual solutions.  The radius and
Hölder price come before the family index.  No derivative of the sought
order enters the source; the original time-dependent scalar is retained. -/
theorem c30rTod6_the_true_smooth_nonlinear_graph_family_gains_two_holder_derivatives_of_each_fixed_word_on_a_common_interior_ball
 {T:Type*}[Nonempty T](z:V)(R α ℓ B:ℝ)(rp:0<R)(r1:R≤1/2)(ap:0<α)(a1:α<1)(lp:0<ℓ)(bp:0≤B)
 (u:T→V→ℝ)(O:T→Set J)(op:∀t,IsOpen (O t))(F:T→Ix3→J→ℝ)(G:T→J→ℝ)
 (fs:∀t i,ContDiffOn ℝ ∞ (F t i) (O t))(gs:∀t,ContDiffOn ℝ ∞ (G t) (O t))
 (I:List Ix3)(ne:I≠[]):
 let Ω:Opens V:=⟨ball z (2*R),isOpen_ball⟩
 let j:=fun t=>actualGraphFullJetDisplay (u t)
 let A:=fun t=>actualGraphJetLeadingMatrix (F t) (j t)
 (∀t,ContDiffOn ℝ ∞ (u t) Ω)→(∀t,MapsTo (j t) Ω (O t))→
 (∀t φ,SmoothLocalTest Ω φ→(∫x,stationaryGraphWeakIntegrand (fun y i=>F t i (j t y)) (G t∘j t) φ x)=0)→
 (∃b≥0,∀t x,x∈ball z R→‖fderiv ℝ (j t) x‖≤b)→
 (∀n:ℕ,∃b≥0,∀t x,x∈ball z R→(∀i,‖iteratedFDeriv ℝ n (F t i) (j t x)‖≤b) ∧ ‖iteratedFDeriv ℝ n (G t) (j t x)‖≤b)→
 (∀K:List Ix3,K.length≤I.length+1→∃c≥0,∀t,ActualGraphLocalScalarHolderBound (ball z R) α c (actualGraphIteratedAxisDerivative K (u t)))→
 (∀t x,x∈ball z R→∀i j,A t x i j=A t x j i)→
 (∀t x,x∈ball z R→∀v:V,ℓ*‖v‖^2≤spinPhysicalQuadratic (A t x) (fun i=>v i))→
 (∀t i j,ActualGraphLocalScalarHolderBound (ball z R) α B (fun x=>A t x i j))→
 ∃r>0,r≤R/8 ∧ ∃C≥0,∀t i j,ActualGraphLocalScalarHolderBound (ball z r) α C (actualGraphIteratedAxisDerivative (i::j::I) (u t)):=by
 intro Ω j A uc maps weak jb jets words sy el coeff
 have sub:ball z R⊆(Ω:Set V):=ball_subset_ball (by linarith only [rp])
 have diam:∀x∈ball z R,∀y∈ball z R,‖x-y‖≤1:=by
   intro x hx y hy
   have h:=dist_triangle x z y
   rw [←dist_eq_norm]
   have px:=mem_ball.mp hx;have py:=mem_ball.mp hy;rw [dist_comm z y] at h
   linarith only [px,py,h,r1]
 have diff(t:T)(x:V)(hx:x∈ball z R):DifferentiableAt ℝ (j t) x:=
   ((actualGraph_full_jet_local_regular Ω Ω.isOpen (u t) 1 ((uc t).of_le (by simp))).contDiffAt
     (Ω.isOpen.mem_nhds (sub hx))).differentiableAt one_ne_zero
 obtain ⟨S,Sp,sH⟩:=c30rTod6_the_full_commuted_true_quasilinear_graph_source_has_one_holder_price_for_all_regular_rooms_using_only_original_coefficients_and_strictly_lower_height_words
   (ball z R) (convex_ball z R) α ap a1.le diam u O op F G fs gs I ne (fun t x hx=>maps t (sub hx)) diff jb jets words
 obtain ⟨C₀,Cp,m⟩:=words I (Nat.le_succ _)
 let b:=C₀+S+1
 have pb:0<b:=by dsimp [b];linarith
 have cb:C₀≤b:=by dsimp [b];linarith
 have sb:S≤b:=by dsimp [b];linarith
 have zH(t:T)(i:Ix3):ActualGraphLocalScalarHolderBound (ball z R) α 0 (fun _=>0):=by
   constructor <;> intros <;> simp
 obtain ⟨r,hr,rr,K,Kp,gain⟩:=c30rTod6_the_same_true_linear_holder_hessian_has_a_common_ball_and_price_for_all_coefficient_fields_with_the_original_elliptic_and_holder_reserves
   z R α ℓ B 0 rp (by linarith only [r1]) ap a1 lp bp le_rfl A (fun _ _ _=>0) coeff zH sy el
 refine ⟨r,hr,rr,K*b,mul_nonneg Kp pb.le,?_⟩
 intro t i k
 let v:=actualGraphIteratedAxisDerivative I (u t)
 let src:=(commutedAffineSource (F t) (G t) I).eval (u t)
 have vc:ContDiffOn ℝ 2 v Ω:=actualGraph_original_axis_word_regular Ω I _ 2 ((uc t).of_le (by simp))
 have eq:=c30rTod6_every_nonempty_coordinate_word_of_the_original_smooth_quasilinear_graph_satisfies_the_same_principal_equation_with_its_own_nonstationary_commuted_source
   Ω (O t) (op t) (F t) (G t) (u t) I ne (uc t) (maps t) (fs t) (gs t) (weak t)
 apply (gain t v src b pb vc (fun x hx=>((m t).1 x hx).trans cb)
   (actualGraph_Holder_local_mono_constant _ α _ _ sb _ (sH t)) ?_).2 i k
 intro x hx
 simpa only [actualGraphDriftCorrectedLoad,zero_mul,Finset.sum_const_zero,sub_zero] using eq (sub hx)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_every_nonempty_coordinate_word_of_the_original_smooth_quasilinear_graph_satisfies_the_same_principal_equation_with_its_own_nonstationary_commuted_source
#print axioms EMClassification.Tod4.c30rTod6_the_true_smooth_nonlinear_graph_family_gains_two_holder_derivatives_of_each_fixed_word_on_a_common_interior_ball
