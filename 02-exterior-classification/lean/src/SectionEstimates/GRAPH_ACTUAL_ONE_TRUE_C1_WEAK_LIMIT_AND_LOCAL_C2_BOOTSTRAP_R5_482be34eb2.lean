import TOD4_GRAPH_APPENDIX_ACTUAL_C1_GERM_EXTENSION_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_SAME_HOLDER_HESSIAN
import TOD4_GRAPH_ACTUAL_ODD_FACE_WEAK_PASS_R7

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ContDiff
noncomputable section

set_option maxHeartbeats 6000000 in
/-- The genuine local C¹ weak limit yields a compact admissible
jet chamber and its own C² bootstrap. A cutoff is used only
for the global domain of the difference quotient theorem:
the cutoff graph has the same function and first jet beside
every actual test point and both endpoints of every chord.
The weak nonstationary source is unchanged. -/
theorem actualGraph_same_C1_physical_weak_limit_has_its_own_C2_Holder_Hessian_near_each_admissible_original_jet
    (Ω : Opens SpaceModel) (u : SpaceModel→ℝ) (uC : ContDiffOn ℝ 1 u Ω)
    (z : SpaceModel) (zΩ : z∈Ω)
    (O : Set ActualGraphFullJet) (Oo : IsOpen O) (Jz : actualGraphFullJetDisplay u z∈O)
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (f : ∀ i,ContDiffOn ℝ 2 (F i) O) (g : ContDiffOn ℝ 1 G O)
    (ell : ℝ) (ell₀ : 0<ell)
    (elliptic : ∀ a∈O,∀ v : SpaceModel,ell*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (F i) a (0,0,endUnitAxis j)*v j)*v i)
    (sym : ∀ a∈O,∀ i j,fderiv ℝ (F i) a (0,0,endUnitAxis j)=fderiv ℝ (F j) a (0,0,endUnitAxis i))
    (pos : ∀ a∈O,∀ q : Tangent,q≠0→0<spinPhysicalQuadratic
      (fun i j=>fderiv ℝ (F i) a (0,0,endUnitAxis j)) q)
    (weak : ∀ ψ : SpaceModel→ℝ,SmoothLocalTest Ω ψ→
      (∫ x,stationaryGraphWeakIntegrand (fun x i=>F i (actualGraphFullJetDisplay u x))
        (fun x=>G (actualGraphFullJetDisplay u x)) ψ x)=0) :
    ∃ α>0,α<1∧∃ ρ>0,∃ C≥0,ball z ρ⊆Ω∧ContDiffOn ℝ 2 u (ball z ρ)∧
      ∀ i j,ActualGraphLocalScalarHolderBound (ball z ρ) α C (fun x=>graphCoreHessian u x i j) := by
  let J := actualGraphFullJetDisplay u
  obtain ⟨b,b₀,bO⟩ := Metric.mem_nhds_iff.mp (Oo.mem_nhds Jz)
  let K := closedBall (J z) (b/2)
  have KO : K⊆O := (closedBall_subset_ball (half_lt_self b₀)).trans bO
  have JC := actualGraph_true_C1_continuous_display Ω u uC
  have near : ∀ᶠ x in 𝓝 z,x∈Ω∧J x∈ball (J z) (b/2) :=
    (Ω.isOpen.eventually_mem zΩ).and
      ((JC.continuousAt (Ω.isOpen.mem_nhds zΩ)).eventually
        (isOpen_ball.mem_nhds (mem_ball_self (half_pos b₀))))
  obtain ⟨e,e₀,E⟩ := Metric.mem_nhds_iff.mp near
  let s := e/2
  let d := s/2
  have s₀ : 0<s := half_pos e₀
  have d₀ : 0<d := half_pos s₀
  have se : s<e := half_lt_self e₀
  have ds : d<s := half_lt_self s₀
  have cutS : closedBall z s⊆ball z e := closedBall_subset_ball se
  have eo : ball z e⊆Ω := fun x X=>(E X).1
  obtain ⟨U,UC,_,⟨L,UL⟩,_,_,_,same⟩ :=
    actualGraph_C1_compact_extension_on_germ z s e s₀ se u (uC.mono eo)
  let JU := actualGraphFullJetDisplay U
  have sameJet (x : SpaceModel) (X : x∈closedBall z s) : JU x=J x := by
    unfold JU J actualGraphFullJetDisplay
    rw [(same x X).self_of_nhds,(same x X).fderiv_eq]
  have atK (x : SpaceModel) (X : x∈closedBall z s) : JU x∈K := by
    rw [sameJet x X]
    exact ball_subset_closedBall (E (cutS X)).2
  let R := min 1 (d/4)
  have R₀ : 0<R := lt_min zero_lt_one (by positivity)
  have RR : R≤1 := min_le_left _ _
  have Rd : 3*R<d := by
    have A : R≤d/4 := min_le_right _ _
    linarith only [d₀,A]
  have axis (k : Ix3) : ‖endUnitAxis k‖=1 := by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one k
  have seg (k : Ix3) (h : ℝ) (_h₀ : 0 < |h|) (hR : |h| < R) :
      ∀ᵐ x ∂(volume : Measure SpaceModel),x∈closedBall z (2*R)→
        ∀ t∈Icc (0:ℝ) 1,actualGraphOriginalChord U (endUnitAxis k) h x t∈K := by
    apply Filter.Eventually.of_forall
    intro x X t T
    have Xs : x∈closedBall z s := closedBall_subset_closedBall (by linarith only [R₀,Rd,ds]) X
    have Y : x+h • endUnitAxis k∈closedBall z s := by
      apply mem_closedBall.mpr
      have Xd := mem_closedBall.mp X
      have eD : dist (x+h • endUnitAxis k) x=|h| := by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,axis,mul_one]
      linarith only [dist_triangle (x+h • endUnitAxis k) x z,Xd,eD,hR,Rd,ds]
    exact (convex_closedBall (J z) (b/2)) (atK x Xs) (atK _ Y)
      (sub_nonneg.mpr T.2) T.1 (by ring : 1-t+t=1)
  have jo : MapsTo JU (closedBall z d) O :=
    fun x X=>KO (atK x (closedBall_subset_closedBall ds.le X))
  have JUC : ContinuousOn JU (closedBall z d) :=
    (actualGraph_true_C1_continuous_display (⊤ : Opens SpaceModel) U UC.contDiffOn).mono
      (fun _ _=>Set.mem_univ _)
  have hF (i : Ix3) : IntegrableOn (fun x=>F i (JU x)) (closedBall z d) volume :=
    ((f i).continuousOn.comp JUC jo).integrableOn_compact (isCompact_closedBall _ _)
  have hG : IntegrableOn (fun x=>G (JU x)) (closedBall z d) volume :=
    (g.continuousOn.comp JUC jo).integrableOn_compact (isCompact_closedBall _ _)
  have hweak (ψ : SpaceModel→ℝ) (sψ : ContDiff ℝ ∞ ψ) (ψS : tsupport ψ⊆ball z d) :
      (∫ x,stationaryGraphWeakIntegrand (fun x i=>F i (JU x)) (fun x=>G (JU x)) ψ x)=0 := by
    have hc : HasCompactSupport ψ :=
      (isCompact_closedBall z d).of_isClosed_subset (isClosed_tsupport _) (ψS.trans ball_subset_closedBall)
    have sub : ball z d⊆Ω := (ball_subset_ball (ds.trans se).le).trans eo
    have old := weak ψ ⟨sψ,hc,ψS.trans sub⟩
    refine (integral_congr_ae (.of_forall (fun x=>?_))).trans old
    by_cases X : x∈tsupport ψ
    · have Z : x∈closedBall z s := (ball_subset_closedBall.trans (closedBall_subset_closedBall ds.le)) (ψS X)
      simp only [stationaryGraphWeakIntegrand,sameJet x Z]; rfl
    · exact (actualGraphFace_integrand_vanish_of_no_support _ _ ψ x X).trans
        (actualGraphFace_integrand_vanish_of_no_support _ _ ψ x X).symm
  have fK (i : Ix3) : ContinuousOn (fderiv ℝ (F i)) K :=
    (contDiffOn_zero.mp (((f i).of_le (by norm_num : (1:WithTop ℕ∞)≤2)).fderiv_of_isOpen Oo
      (by simp) : ContDiffOn ℝ 0 (fderiv ℝ (F i)) O)).mono KO
  have gK : ContinuousOn (fderiv ℝ G) K :=
    (contDiffOn_zero.mp ((g.fderiv_of_isOpen Oo (by simp)) : ContDiffOn ℝ 0 (fderiv ℝ G) O)).mono KO
  obtain ⟨α,α₀,α₁,ρ,ρ₀,C,C₀,P,HH⟩ := actualGraph_quasilinear_same_weak_solution_Holder_Hessian F G U L UL z R d ell
    R₀ RR Rd ell₀ K (isCompact_closedBall _ _)
    (fun i a A=>((f i).contDiffAt (Oo.mem_nhds (KO A))).differentiableAt (by norm_num))
    fK (fun a A=>(g.contDiffAt (Oo.mem_nhds (KO A))).differentiableAt (by simp)) gK
    (fun a A=>elliptic a (KO A)) seg hF hG hweak O Oo f g
    (jo (mem_closedBall_self d₀.le)) sym pos
  let ρ' := min ρ d
  have sub : ball z ρ'⊆ball z d := ball_subset_ball (min_le_right _ _)
  have inS : ball z ρ'⊆closedBall z s :=
    sub.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall ds.le))
  have sameHess (x : SpaceModel) (X : x∈ball z ρ') (i j : Ix3) :
      graphCoreHessian U x i j=graphCoreHessian u x i j := by
    obtain ⟨N,NE,No,XN⟩ := _root_.mem_nhds_iff.mp (same x (inS X))
    have germ : graphDir (endUnitAxis j) U=ᶠ[𝓝 x] graphDir (endUnitAxis j) u := by
      filter_upwards [No.eventually_mem XN] with y Y
      have eY : U=ᶠ[𝓝 y] u := (No.eventually_mem Y).mono NE
      exact congrArg (fun v : SpaceModel→L[ℝ]ℝ=>v (endUnitAxis j)) eY.fderiv_eq
    change fderiv ℝ (graphDir (endUnitAxis j) U) x (endUnitAxis i)=
      fderiv ℝ (graphDir (endUnitAxis j) u) x (endUnitAxis i)
    rw [germ.fderiv_eq]
  have inside : ball z ρ'⊆ball z ρ := ball_subset_ball (min_le_left _ _)
  refine ⟨α,α₀,α₁,ρ',lt_min ρ₀ d₀,C,C₀,sub.trans ((ball_subset_ball (ds.trans se).le).trans eo),
    (P.mono inside).congr (fun x X=>(same x (inS X)).self_of_nhds.symm),?_⟩
  intro i j
  refine ⟨fun x X=>?_,fun x X y Y=>?_⟩
  · change |graphCoreHessian u x i j| ≤ C
    rw [←sameHess x X i j]
    exact (HH i j).1 x (inside X)
  · change |graphCoreHessian u x i j-graphCoreHessian u y i j| ≤ C*‖x-y‖^α
    rw [←sameHess x X i j,←sameHess y Y i j]
    exact (HH i j).2 x (inside X) y (inside Y)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_C1_physical_weak_limit_has_its_own_C2_Holder_Hessian_near_each_admissible_original_jet
