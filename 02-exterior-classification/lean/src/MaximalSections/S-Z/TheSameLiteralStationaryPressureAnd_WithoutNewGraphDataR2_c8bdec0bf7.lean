import C30RTod5TheSameScaledStationaryOuterGraphsObtainTheirCommonFirstHolderJetFromTheirLiteralPressureWithoutAnyHessianPriceR3
import C30RTod6TheOriginalNonstationaryCurrentAndItsPhysicalTimeForceOwnAUniformInitialHolderHessianOnTheirTrueSmallSlopeJetChamber
import C30RTod5TheSameFullGraphJetHasItsOwnDerivativeBoundFromItsOriginalNineHessianSlotsR2
import C30RTod6TheActualNonstationaryFamilyHasUniformEstimatesForEveryFixedSpatialOrderOnEveryPrescribedCompactSubsetOfItsSamePhysicalBuffer
import C30RTod5TheSameClassicalStationaryPressureOnItsTruePhysicalBallPaysItsOwnCompactWeakIdentityR2

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "J" => (SpaceModel×SpaceModel)
local notation "Jf" => ActualGraphFullJet

private theorem c30rTod5_stationaryFullJetProjection_norm (z:Jf):
    ‖actualGraphStationaryJetProject z‖≤‖z‖:=by
  change max ‖z.1‖ ‖z.2.2‖ ≤ max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖)
  exact max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))

private theorem c30rTod5_stationaryFullJetProjection_lit (u:V→ℝ)(x:V):
    actualGraphStationaryJetProject (actualGraphFullJetDisplay u x)=
      (x,actualGraphSpatialLiftSlope u x):=rfl

/-- The full-jet lift of a stationary flux merely forgets the height slot.
The control on its mixed derivatives is the same one, at the actual jet. -/
theorem c30rTod5_a_stationary_flux_keeps_its_actual_jet_bounds_under_the_true_linear_forgetful_projection
    (F:J→ℝ)(O:Set J)(Oo:IsOpen O)(fs:ContDiffOn ℝ ∞ F O)
    (z:Jf)(hz:actualGraphStationaryJetProject z∈O)(n:ℕ)(C:ℝ)(C0:0≤C)
    (price:‖iteratedFDeriv ℝ n F (actualGraphStationaryJetProject z)‖≤C):
    ‖iteratedFDeriv ℝ n (F∘actualGraphStationaryJetProject) z‖≤C:=by
  let P:=actualGraphStationaryJetProject
  let O':=P ⁻¹' O
  have O'o:IsOpen O':=Oo.preimage P.continuous
  have hz':z∈O':=hz
  have fa:ContDiffAt ℝ ∞ F (P z):=fs.contDiffAt (Oo.mem_nhds hz)
  have fb:ContDiffAt ℝ ∞ (F∘P) z:=fa.comp z P.contDiff.contDiffAt
  change ‖iteratedFDeriv ℝ n (F∘P) z‖≤C
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv O'o.uniqueDiffOn (fb.of_le (by simp)) hz',
    P.iteratedFDerivWithin_comp_right fs Oo.uniqueDiffOn O'o.uniqueDiffOn hz' (by simp),
    iteratedFDerivWithin_eq_iteratedFDeriv Oo.uniqueDiffOn (fa.of_le (by simp)) hz]
  apply ContinuousMultilinearMap.opNorm_le_bound C0
  intro m
  have h₀:‖iteratedFDeriv ℝ n F (P z) (fun j=>P (m j))‖≤C*∏j,‖P (m j)‖:=
    ((iteratedFDeriv ℝ n F (P z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right price (by positivity))
  exact h₀.trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun j _=>norm_nonneg (P (m j)))
      (fun j _=>c30rTod5_stationaryFullJetProjection_norm (m j))) C0)

/-- Apply the already established buffered commuted equation to the same
stationary roof.  The height coordinate is forgotten by the flux, not
by the actual graph jet. No hypothesis on higher derivatives of u is
introduced. -/
theorem c30rTod5_the_same_stationary_physical_graph_family_has_every_interior_derivative_from_its_actual_pressure_and_all_independent_slope_jets
    {I:Type*}[Nonempty I](F:I→Ix3→J→ℝ)(u:I→V→ℝ)(O:Set J)(Oo:IsOpen O)(Ov:Convex ℝ O)
    (L:NNReal)(ell B:ℝ)(ep:0<ell)(B0:0≤B)
    (us:∀a,ContDiffOn ℝ ∞ (u a) (ball 0 2))
    (ud:∀a x,x∈ball (0:V) 2→‖fderiv ℝ (u a) x‖≤(L:ℝ))
    (ub:∀a x,x∈ball (0:V) 2→|u a x|≤B)
    (room:∀a x,x∈ball (0:V) 2→(x,actualGraphSpatialLiftSlope (u a) x)∈O)
    (fs:∀a i,ContDiffOn ℝ ∞ (F a i) O)
    (jet:∀n:ℕ,∃C≥0,∀a i z,z∈O→‖iteratedFDeriv ℝ n (F a i) z‖≤C)
    (ellip:∀a z,z∈O→∀v:V,ell*‖v‖^2≤∑i:Ix3,
      (∑j:Ix3,fderiv ℝ (F a i) z (0,endUnitAxis j)*v j)*v i)
    (sym:∀a z,z∈O→∀i j,fderiv ℝ (F a i) z (0,endUnitAxis j)=
      fderiv ℝ (F a j) z (0,endUnitAxis i))
    (law:∀a x,x∈ball (0:V) 2→∑i:Ix3,
      graphDir (endUnitAxis i) (fun y=>F a i (y,actualGraphSpatialLiftSlope (u a) y)) x=0):
    ∃r>0,r≤1/8 ∧ ∀K:Set V,IsCompact K→K⊆ball 0 r→
      ∀n:ℕ,∃C≥0,∀a x,x∈K→‖iteratedFDeriv ℝ n (u a) x‖≤C:=by
  obtain ⟨b,b0,fb⟩:=jet 1
  have B₁(a:I)(i:Ix3)(z:J)(hz:z∈O):‖fderiv ℝ (F a i) z‖≤b:=by
    rw [←norm_iteratedFDeriv_one]
    exact fb a i z hz
  obtain ⟨α,C,ap,a1,C0,first⟩:=
    c30rTod5_the_same_rescaled_classical_graphs_have_one_uniform_first_holder_jet_before_any_hessian_estimate
      F u O Oo Ov L b ell b0 ep (fun a=>(us a).of_le (by simp)) ud room
      (fun a i=>(fs a i).of_le (by simp)) B₁ ellip law
  let R:ℝ:=1/8
  have Rp:0<R:=by norm_num [R]
  let U:=ball (0:V) R
  let Ω₀:Opens V:=⟨ball 0 (2*R),isOpen_ball⟩
  have H₂:(Ω₀:Set V)⊆ball 0 2:=ball_subset_ball (by norm_num [R])
  have H₁:U⊆(Ω₀:Set V):=ball_subset_ball (by norm_num [R])
  let P:=actualGraphStationaryJetProject
  let O':Set Jf:=P ⁻¹' O
  let G:I→Ix3→Jf→ℝ:=fun a i=>F a i∘P
  let Z:I→Jf→ℝ:=fun _ _=>0
  let j:I→V→Jf:=fun a=>actualGraphFullJetDisplay (u a)
  let A:I→V→Matrix Ix3 Ix3 ℝ:=fun a=>actualGraphJetLeadingMatrix (G a) (j a)
  have O'o:IsOpen O':=Oo.preimage P.continuous
  have O'v:Convex ℝ O':=Ov.linear_preimage P.toLinearMap
  have uc0(a:I):ContDiffOn ℝ ∞ (u a) Ω₀:=(us a).mono H₂
  have inO0(a:I):MapsTo (j a) Ω₀ O':=fun x hx=>room a x (H₂ hx)
  have gs(a:I)(i:Ix3):ContDiffOn ℝ ∞ (G a i) O':=
    (fs a i).comp P.contDiff.contDiffOn (fun _ hz=>hz)
  have jw0(a:I):ContDiffOn ℝ ∞ (j a) Ω₀:=
    actualGraph_true_jet_local_regular Ω₀ (u a) ∞ (by simpa using uc0 a)
  have dg(a:I)(i:Ix3)(x:V)(hx:x∈Ω₀):
      fderiv ℝ (G a i) (j a x)=(fderiv ℝ (F a i) (P (j a x))).comp P:=by
    have df:=((fs a i).contDiffAt (Oo.mem_nhds (inO0 a hx))).differentiableAt (by simp)
    exact (df.hasFDerivAt.comp (j a x) P.hasFDerivAt).fderiv
  have matrix(a:I)(x:V)(hx:x∈Ω₀)(i k:Ix3):
      A a x i k=actualGraphOuterActualSlopePrincipal (F a) (u a) x i k:=
    congrArg (fun T:Jf→L[ℝ]ℝ=>T (0,0,endUnitAxis k)) (dg a i x hx)
  have cf(a:I)(i:Ix3):ContDiffOn ℝ 1 (fun x=>G a i (j a x)) Ω₀:=
    ((gs a i).comp (jw0 a) (inO0 a)).of_le (by simp)
  have weak0(a:I)(φ:V→ℝ)(t:SmoothLocalTest Ω₀ φ):
      (∫x,stationaryGraphWeakIntegrand (fun y i=>G a i (j a y)) (Z a∘j a) φ x)=0:=
    c30rTod5_the_actual_classical_stationary_flux_zero_pays_its_own_original_compact_tests Ω₀
      (fun y i=>G a i (j a y)) (cf a) (fun x hx=>law a x (H₂ hx)) φ t
  have jet0(n:ℕ):∃C≥0,∀a z,z∈O'→
      (∀i,‖iteratedFDeriv ℝ n (G a i) z‖≤C)∧‖iteratedFDeriv ℝ n (Z a) z‖≤C:=by
    obtain ⟨C,C0,raw⟩:=jet n
    refine ⟨C,C0,fun a z hz=>⟨fun i=>?_,?_⟩⟩
    · exact c30rTod5_a_stationary_flux_keeps_its_actual_jet_bounds_under_the_true_linear_forgetful_projection
        (F a i) O Oo (fs a i) z hz n C C0 (raw a i _ hz)
    · by_cases nz:n=0
      · subst n; simpa only [Z,norm_iteratedFDeriv_zero,norm_zero] using C0
      · change ‖iteratedFDeriv ℝ n (fun _:Jf=>(0:ℝ)) z‖≤C
        rw [iteratedFDeriv_const_of_ne nz,Pi.zero_apply,norm_zero]
        exact C0
  have eSym(a:I)(x:V)(hx:x∈Ω₀)(i k:Ix3):A a x i k=A a x k i:=
    (matrix a x hx i k).trans ((sym a _ (room a x (H₂ hx)) i k).trans (matrix a x hx k i).symm)
  have ePos(a:I)(x:V)(hx:x∈Ω₀)(w:V):ell*‖w‖^2≤spinPhysicalQuadratic (A a x) (fun i=>w i):=by
    have rwq:spinPhysicalQuadratic (A a x) (fun i=>w i)=
        ∑i:Ix3,(∑k:Ix3,fderiv ℝ (F a i) (x,actualGraphSpatialLiftSlope (u a) x) (0,endUnitAxis k)*w k)*w i:=by
      unfold spinPhysicalQuadratic
      simp only [Finset.sum_mul,matrix a x hx]
      exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun k _=>by
        change
          fderiv ℝ (F a i) (x,actualGraphSpatialLiftSlope (u a) x) (0,endUnitAxis k)*w i*w k=
          fderiv ℝ (F a i) (x,actualGraphSpatialLiftSlope (u a) x) (0,endUnitAxis k)*w k*w i
        ring))
    rw [rwq]
    exact ellip a _ (room a x (H₂ hx)) w
  let D₀:=B+(L:ℝ)+C
  have D₀p:0≤D₀:=by dsimp only [D₀];positivity
  have dH(a:I):ActualGraphLocalScalarHolderBound U α D₀ (u a):=by
    refine ⟨fun x hx=>(ub a x (H₂ (H₁ hx))).trans (by dsimp only [D₀];linarith only [C0,L.2]),fun x hx y hy=>?_⟩
    rw [←Real.norm_eq_abs]
    have hn:‖x-y‖≤1:=(norm_sub_le x y).trans (by
      have h₁:‖x‖<R:=by simpa only [U,mem_ball,dist_zero_right] using hx
      have h₂:‖y‖<R:=by simpa only [U,mem_ball,dist_zero_right] using hy
      norm_num [R] at h₁ h₂
      linarith only [h₁,h₂])
    have hα:‖x-y‖≤‖x-y‖^α:=by
      by_cases hz:‖x-y‖=0
      · simp [hz,Real.zero_rpow ap.ne']
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) hn a1.le
    have h:= (convex_ball (0:V) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>((us a).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
      (fun z hz=>ud a z hz) (H₂ (H₁ hy)) (H₂ (H₁ hx))
    have hLR:(L:ℝ)≤D₀:=by dsimp only [D₀];linarith only [B0,C0]
    exact h.trans (mul_le_mul hLR hα (norm_nonneg _) D₀p)
  have dV(a:I)(i:Ix3):ActualGraphLocalScalarHolderBound U α D₀ (graphDir (endUnitAxis i) (u a)):=
    actualGraph_Holder_local_mono_constant _ _ _ _ (by dsimp only [D₀];linarith only [B0,L.2]) _ (first a i)
  obtain ⟨r,rp,rR,D,D0,Ahold,Hess⟩:=
    c30rTod6_the_nonstationary_graphs_on_the_same_true_regular_jet_chamber_pay_a_common_initial_holder_hessian_from_only_their_original_holder_slopes
      0 R α ell D₀ Rp (by norm_num [R]) ap a1 ep D₀p u (fun _=>O') (fun _=>O')
      (fun _=>O'o) (fun _=>O'v) (fun _=>Subset.rfl) G Z gs (fun _=>contDiffOn_const)
      uc0 inO0 (fun a x hx=>inO0 a (H₁ hx)) weak0 (fun n _=>jet0 n) dH dV
      (fun a x hx=>eSym a x (H₁ hx)) (fun a x hx=>ePos a x (H₁ hx))
  let Ω:Opens V:=⟨ball 0 r,isOpen_ball⟩
  have subU:(Ω:Set V)⊆U:=ball_subset_ball (rR.trans (by norm_num [R]))
  have sub:(Ω:Set V)⊆Ω₀:=subU.trans H₁
  have uc(a:I):ContDiffOn ℝ ∞ (u a) Ω:=(uc0 a).mono sub
  have weak(a:I)(φ:V→ℝ)(t:SmoothLocalTest Ω φ):
      (∫x,stationaryGraphWeakIntegrand (fun y i=>G a i (j a y)) (Z a∘j a) φ x)=0:=
    weak0 a φ ⟨t.1,t.2.1,t.2.2.trans sub⟩
  have base(Iword:List Ix3)(short:Iword.length≤2):
      ∃C≥0,∀a,ActualGraphLocalScalarHolderBound Ω α C (actualGraphIteratedAxisDerivative Iword (u a)):=by
    cases Iword with
    | nil => exact ⟨D₀,D₀p,fun a=>actualGraph_local_Holder_mono_domain _ _ subU _ _ _ (dH a)⟩
    | cons i Iword =>
      cases Iword with
      | nil => exact ⟨D₀,D₀p,fun a=>actualGraph_local_Holder_mono_domain _ _ subU _ _ _ (dV a i)⟩
      | cons k Iword =>
        cases Iword with
        | nil => exact ⟨D,D0,fun a=>Hess a i k⟩
        | cons j Iword =>
          simp only [List.length_cons] at short
          omega
  choose h hp hess using (fun i k:Ix3=>base [i,k] (by simp))
  let H:=∑i:Ix3,∑k:Ix3,h i k
  have H0:0≤H:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun k _=>hp i k))
  have jbd:∃C≥0,∀a x,x∈Ω→‖fderiv ℝ (j a) x‖≤C:=by
    refine ⟨1+(L:ℝ)+‖actualGraphWrittenDualCLM‖*(9*H),by positivity,fun a x hx=>?_⟩
    exact c30rTod5_the_literal_full_graph_jet_has_a_uniform_differential_from_its_own_first_and_second_slots
      (u a) x L H L.2 H0 (((uc a).contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by simp)) (ud a x (H₂ (sub hx)))
      (fun i k=>((hess i k a).1 x hx).trans ((Finset.single_le_sum (fun k _=>hp i k) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun k _=>hp i k)) (Finset.mem_univ i))))
  have dj(n:ℕ):∃C≥0,∀a x,x∈Ω→
      (∀i,‖iteratedFDeriv ℝ n (G a i) (j a x)‖≤C)∧‖iteratedFDeriv ℝ n (Z a) (j a x)‖≤C:=by
    obtain ⟨C,C0,raw⟩:=jet0 n
    exact ⟨C,C0,fun a x hx=>raw a (j a x) (inO0 a (sub hx))⟩
  have eHold(a:I)(i k:Ix3):ActualGraphLocalScalarHolderBound Ω α D (fun x=>A a x i k):=
    actualGraph_local_Holder_mono_domain _ _ subU _ _ _ (Ahold a i k)
  refine ⟨r,rp,rR.trans (by norm_num [R]),?_⟩
  intro K kc subK n
  exact c30rTod6_the_actual_buffered_smooth_nonlinear_graph_family_has_uniform_spatial_frechet_jets_of_every_prescribed_order_on_each_preassigned_interior_compact
      Ω α ell D ap a1 ep D0 u (fun _=>O') (fun _=>O'o) G Z gs
      (fun _=>contDiffOn_const) uc (fun a x hx=>inO0 a (sub hx)) weak jbd dj base
      (fun a x hx=>eSym a x (sub hx)) (fun a x hx=>ePos a x (sub hx)) eHold
      K kc subK n

#print axioms c30rTod5_the_same_stationary_physical_graph_family_has_every_interior_derivative_from_its_actual_pressure_and_all_independent_slope_jets
end
end EMClassification.Tod4
