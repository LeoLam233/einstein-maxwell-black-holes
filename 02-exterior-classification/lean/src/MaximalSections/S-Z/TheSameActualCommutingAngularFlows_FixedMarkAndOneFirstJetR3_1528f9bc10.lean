import C30RSeatEndsFirstJetRigidityOfTheSmoothPhysicalAngularMetricInTheChosenChartPropagatesOverTheWholeGenuineConnectedLabelComponentR5
import C30RSeatEndsZeroVelocityOfTheActualAngularActionAtOneMarkFixesThatSameMarkForEveryOriginalTimeR3
import C30RSeatEndsTod6.C30RSeatEndsAnExactOriginalAngularReturnAtANonstationaryMarkHasIdentityFirstJetAfterTwoTrueTimeStepsForItsGenuinePositivePhysicalFormR6

namespace EMClassification.Tod4
open Set Function Filter Manifold C30RSeatEnds
open scoped ContDiff Topology Manifold
noncomputable section
set_option autoImplicit false

local notation "A2" => ℝ×ℝ
local notation "Im" => 𝓘(ℝ,ℝ×ℝ)
local notation "It" => 𝓘(ℝ,ℝ)
local notation "Form" => A2→L[ℝ]A2→L[ℝ]ℝ

variable {C : Type*} [TopologicalSpace C] [ChartedSpace A2 C] [IsManifold Im ∞ C] [T2Space C]

/-- A geometric simplification of the shared-axis argument. A second
commuting physical angular isometry flow cannot move a pole of a
nontrivial first flow. Otherwise its nonzero initial velocity gives
a fixed vector of every first-flow derivative at that very pole.
Each squared derivative would then be the identity in the actual
positive screen, and first-jet rigidity would force the entire first
flow to be trivial. At the resulting common fixed point it suffices
to identify the two linear time actions to identify the flows on
the entire same connected physical angular surface. -/
theorem c30rTod5_two_commuting_true_isometry_flows_of_the_same_smooth_physical_screen_have_a_common_pole_and_are_determined_there_by_their_actual_angular_first_jets
    (conn : IsConnected (univ : Set C))
    (γ : C→Form) (G : C→A2→Form)
    (positive : ∀ p v,v≠0→0<γ p v v) (symm : ∀ p v w,γ p v w=γ p w v)
    (read : ∀ p q,q∈(chartAt A2 p).source→∀ v w,γ q v w=G p (chartAt A2 p q)
      (mfderiv Im Im (chartAt A2 p) q v) (mfderiv Im Im (chartAt A2 p) q w))
    (smooth : ∀ p x,x∈(chartAt A2 p).target→ContDiffAt ℝ ∞ (G p) x)
    (P Q : ℝ→C→C)
    (pG : ∀ s t x,P (s+t) x=P s (P t x)) (qG : ∀ s t x,Q (s+t) x=Q s (Q t x))
    (p0 : ∀ x,P 0 x=x) (q0 : ∀ x,Q 0 x=x)
    (pS : ContMDiff (ModelWithCorners.prod It Im) Im ∞ (fun z : ℝ×C=>P z.1 z.2))
    (qS : ContMDiff (ModelWithCorners.prod It Im) Im ∞ (fun z : ℝ×C=>Q z.1 z.2))
    (pIso : ∀ s q u v,γ (P s q) (mfderiv Im Im (P s) q u) (mfderiv Im Im (P s) q v)=γ q u v)
    (qIso : ∀ s q u v,γ (Q s q) (mfderiv Im Im (Q s) q u) (mfderiv Im Im (Q s) q v)=γ q u v)
    (comm : ∀ s t x,P s (Q t x)=Q t (P s x))
    (move : ∃ s x,P s x≠x) (p : C)
    (pole : deriv (fun s : ℝ=>chartAt A2 p (P s p)) 0=0) :
    (∀ s,P s p=p ∧ Q s p=p) ∧
    ∀ (b : ℝ), (∀ t,mfderiv Im Im (P (b*t)) p=mfderiv Im Im (Q t) p)→∀ t x,Q t x=P (b*t) x := by
  have pf : ∀ s,P s p=p :=
    (vanishing_of_the_true_chart_velocity_of_a_jointly_smooth_original_stationary_action_is_equivalent_to_the_same_mark_being_fixed_for_every_native_time
      P pG p0 pS p).mp pole
  have ps (s : ℝ) : ContMDiff Im Im ∞ (P s) := pS.comp (contMDiff_const.prodMk contMDiff_id)
  have qs (s : ℝ) : ContMDiff Im Im ∞ (Q s) := qS.comp (contMDiff_const.prodMk contMDiff_id)
  let f (t : ℝ) := Q t p
  let v : A2 := mfderiv It Im f 0 (1:ℝ)
  have f0 : f 0=p := q0 p
  have fs : ContMDiff It Im ∞ f := qS.comp (contMDiff_id.prodMk contMDiff_const)
  have vf (s : ℝ) : mfderiv Im Im (P s) p v=v := by
    have eq : P s∘f=f := funext (fun t=>(comm s t p).trans (congrArg (Q t) (pf s)))
    have d := mfderiv_comp (I:=It) (I':=Im) (I'':=Im) (0:ℝ)
      ((ps s).mdifferentiableAt (by simp)) (fs.mdifferentiableAt (by simp))
    rw [eq,f0] at d
    have at1 := congrArg (fun L : ℝ→L[ℝ]A2=>L (1:ℝ)) d
    exact at1.symm
  have vz : v=0 := by
    by_contra nv
    obtain ⟨s,x,nontrivial⟩ := move
    let t := s/2
    have Qp (u w : A2) : γ p (mfderiv Im Im (P t) p u) (mfderiv Im Im (P t) p w)=γ p u w := by
      simpa only [pf t] using pIso t p u w
    have sq := a_linear_return_of_a_positive_actual_two_slot_form_fixing_a_nonzero_angular_vector_squares_to_the_identity
      (γ p) (positive p) (mfderiv Im Im (P t) p) Qp v nv (vf t)
    have pp : P (t+t)=P t∘P t := funext (fun x=>pG t t x)
    have d : mfderiv Im Im (P (t+t)) p=ContinuousLinearMap.id ℝ A2 := by
      rw [pp,mfderiv_comp p ((ps t).mdifferentiableAt (by simp)) ((ps t).mdifferentiableAt (by simp)),pf t]
      exact sq
    have whole := an_original_smooth_physical_angular_isometry_with_one_fixed_first_jet_fixes_its_entire_real_connected_component
      γ G positive symm read smooth (P (t+t)) (ps (t+t)) (pIso (t+t)) univ conn p (mem_univ _) (pf _) d x (mem_univ _)
    have e : t+t=s := by dsimp only [t]; ring
    exact nontrivial (e ▸ whole)
  have qf : ∀ s,Q s p=p := by
    apply (vanishing_of_the_true_chart_velocity_of_a_jointly_smooth_original_stationary_action_is_equivalent_to_the_same_mark_being_fixed_for_every_native_time
      Q qG q0 qS p).mp
    let c := extChartAt Im p
    have C' : MDifferentiableAt Im Im c (f 0) := by
      rw [f0]
      exact mdifferentiableAt_extChartAt (I:=Im) (mem_chart_source A2 p)
    have d := mfderiv_comp (I:=It) (I':=Im) (I'':=Im) (0:ℝ)
      C' (fs.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,f0,mfderiv_extChartAt_self] at d
    have e := congrArg (fun L : ℝ→L[ℝ]A2=>L (1:ℝ)) d
    change deriv (fun s : ℝ=>chartAt A2 p (Q s p)) 0=v at e
    exact e.trans vz
  refine ⟨fun s=>⟨pf s,qf s⟩,?_⟩
  intro b e t x
  let U := Q (-t)∘P (b*t)
  have us : ContMDiff Im Im ∞ U := (qs (-t)).comp (ps (b*t))
  have uI (p' : C) (v w : A2) :
      γ (U p') (mfderiv Im Im U p' v) (mfderiv Im Im U p' w)=γ p' v w := by
    rw [show mfderiv Im Im U p'=(mfderiv Im Im (Q (-t)) (P (b*t) p')).comp
      (mfderiv Im Im (P (b*t)) p') from mfderiv_comp p' ((qs _).mdifferentiableAt (by simp)) ((ps _).mdifferentiableAt (by simp))]
    change γ (Q (-t) (P (b*t) p'))
      (mfderiv Im Im (Q (-t)) (P (b*t) p') (mfderiv Im Im (P (b*t)) p' v))
      (mfderiv Im Im (Q (-t)) (P (b*t) p') (mfderiv Im Im (P (b*t)) p' w))=γ p' v w
    exact (qIso (-t) (P (b*t) p') _ _).trans (pIso (b*t) p' v w)
  have qI : Q (-t)∘Q t=id := funext (fun x=>by
    change Q (-t) (Q t x)=x
    rw [←qG,neg_add_cancel,q0])
  have ufixed : U p=p := by dsimp only [U,Function.comp_apply]; rw [pf,qf]
  have ud : mfderiv Im Im U p=ContinuousLinearMap.id ℝ A2 := by
    change mfderiv Im Im (Q (-t)∘P (b*t)) p=_
    rw [mfderiv_comp p ((qs _).mdifferentiableAt (by simp)) ((ps _).mdifferentiableAt (by simp)),pf,e]
    have pr := mfderiv_comp (I:=Im) (I':=Im) (I'':=Im) p
      (g:=Q (-t)) (f:=Q t) ((qs _).mdifferentiableAt (by simp)) ((qs _).mdifferentiableAt (by simp))
    rw [qI,mfderiv_id,qf] at pr
    exact pr.symm
  have ux := an_original_smooth_physical_angular_isometry_with_one_fixed_first_jet_fixes_its_entire_real_connected_component
    γ G positive symm read smooth U us uI univ conn p (mem_univ _) ufixed ud x (mem_univ _)
  change Q (-t) (P (b*t) x)=x at ux
  have out := congrArg (Q t) ux
  rw [←qG,add_neg_cancel,q0] at out
  exact out.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_two_commuting_true_isometry_flows_of_the_same_smooth_physical_screen_have_a_common_pole_and_are_determined_there_by_their_actual_angular_first_jets
