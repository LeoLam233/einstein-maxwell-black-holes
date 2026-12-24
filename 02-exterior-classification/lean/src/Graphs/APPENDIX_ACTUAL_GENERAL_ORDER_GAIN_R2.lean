import TOD4_GRAPH_APPENDIX_ACTUAL_NONLINEAR_ALL_WORD_WEAK_AFFINE_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_FULL_JET_AFFINE_SOURCE_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_INHOMOGENEOUS_AFFINE_SCHAUDER_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_AXIS_WORD_FINITE_R5

/-! One actual finite-order gain for the same nonlinear weak
solution, with its original true height, principal matrix, and
both components of the signed differentiated source. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 3000000 in
theorem actualGraph_nonlinear_same_top_word_has_Holder_Hessian
    (z : SpaceModel) (d α C ell : ℝ) (d₀ : 0<d) (d₁ : 2*d≤1/2)
    (α₀ : 0<α) (α₁ : α<1) (C₀ : 0≤C) (ell₀ : 0<ell)
    (u : SpaceModel→ℝ) (I : List Ix3) (hI : I≠[])
    (uC : ContDiffOn ℝ ((I.length:WithTop ENat)+1) u (ball z (3*d)))
    (O K : Set ActualGraphFullJet) (o : IsOpen O) (k : IsCompact K) (cv : Convex ℝ K) (ko : K⊆O)
    (jO : MapsTo (actualGraphFullJetDisplay u) (ball z (3*d)) O)
    (jK : MapsTo (actualGraphFullJetDisplay u) (closedBall z (2*d)) K)
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (f : ∀ i,ContDiffOn ℝ ∞ (F i) O) (g : ContDiffOn ℝ ∞ G O)
    (sym : ∀ x∈closedBall z d,∀ i j,
      actualGraphJetLeadingMatrix F (actualGraphFullJetDisplay u) x i j=
      actualGraphJetLeadingMatrix F (actualGraphFullJetDisplay u) x j i)
    (elliptic : ∀ x∈closedBall z d,∀ w : SpaceModel,ell*‖w‖^2≤∑ i : Ix3,
      (∑ j : Ix3,actualGraphJetLeadingMatrix F (actualGraphFullJetDisplay u) x i j*w j)*w i)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest ⟨ball z (3*d),isOpen_ball⟩ φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>F i (actualGraphFullJetDisplay u y))
        (G∘actualGraphFullJetDisplay u) φ x)=0)
    (H : ∀ J : List Ix3,J.length≤I.length+1→
      ActualGraphLocalScalarHolderBound (closedBall z (2*d)) α C (actualGraphIteratedAxisDerivative J u)) :
    ∃ ρ>0,∃ D≥0,ContDiffOn ℝ 2 (actualGraphIteratedAxisDerivative I u) (ball z ρ) ∧
      ∀ i j,ActualGraphLocalScalarHolderBound (ball z ρ) α D
        (actualGraphIteratedAxisDerivative (i::j::I) u) := by
  let Ω : Opens SpaceModel := ⟨ball z (3*d),isOpen_ball⟩
  let U := closedBall z (2*d)
  let X := actualGraphFullJetDisplay u
  let A : SpaceModel→Matrix Ix3 Ix3 ℝ := actualGraphJetLeadingMatrix F X
  let Q := fun i=>(ActualGraphFullJetExpr.lower (F i) I).eval u
  let v := actualGraphIteratedAxisDerivative I u
  let G' := (ActualGraphFullJetExpr.wordFull G I).eval u
  let S := (ActualGraphFullJetExpr.commutedAffineSource F G I).eval u
  have lI : 1≤I.length := by
    cases I with
    | nil => exact (hI rfl).elim
    | cons j J => simp
  have k₁ : (2:WithTop ENat)≤(I.length:WithTop ENat)+1 := by
    have p : (1:WithTop ENat)≤(I.length:WithTop ENat) := by exact_mod_cast lI
    exact (by norm_num : (2:WithTop ENat)≤1+1).trans (add_le_add_left p 1)
  have xC : ContDiffOn ℝ 1 X Ω := actualGraph_true_jet_C1_of_original_C2 Ω u (uC.of_le k₁)
  have jH : ∀ x∈U,∀ y∈U,‖X x-X y‖≤(1+C+3*C)*‖x-y‖^α :=
    actualGraph_Holder_true_full_jet_from_same_scalar_slots U u
      (fun j=>actualGraphAxisDerivative j u) α C C α₀ α₁.le C₀ C₀
      (actualGraph_compact_ball_diameter_at_most_one z (2*d) d₁)
      (H [] (by simp)) (fun j=>H [j] (by simp)) (fun _ _ _=>rfl)
  have H' (E : ActualGraphFullJetExpr) (b : E.order≤I.length+1)
      (e : E.smooth O) :
      ∃ M≥0,ActualGraphLocalScalarHolderBound U α M (E.eval u) :=
    E.eval_Holder O K o k cv ko e U u α (1+C+3*C) α₀ α₁.le (by positivity) jK jH
      (fun J hj=>⟨C,C₀,H J (hj.trans b)⟩)
  obtain ⟨Cg,Cg₀,gH⟩ := H' _ (ActualGraphFullJetExpr.wordFull_order G I hI)
    (ActualGraphFullJetExpr.wordFull_smooth G I O o g)
  obtain ⟨Cs,Cs₀,sH⟩ := H' _ (ActualGraphFullJetExpr.commutedAffineSource_order F G I hI)
    (ActualGraphFullJetExpr.commutedAffineSource_smooth F G I O o f g)
  have slot (i j : Ix3) : ∃ M≥0,ActualGraphLocalScalarHolderBound U α M (fun y=>A y i j) :=
    H' (.coeff (ActualGraphFullJetExpr.jetPart (F i) (0,0,endUnitAxis j))) (by simp [ActualGraphFullJetExpr.order])
      (ActualGraphFullJetExpr.partial_smooth (F i) (0,0,endUnitAxis j) O o (f i))
  choose R R₀ RH using slot
  let B := C+Cg+Cs+∑ i : Ix3,∑ j : Ix3,R i j
  have bR : 0≤(∑ i : Ix3,∑ j : Ix3,R i j) :=
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>R₀ i j))
  have B₀ : 0≤B := by dsimp only [B]; positivity
  have CR : C≤B := by dsimp only [B]; linarith only [Cg₀,Cs₀,bR]
  have CRg : Cg≤B := by dsimp only [B]; linarith only [C₀,Cs₀,bR]
  have CRs : Cs≤B := by dsimp only [B]; linarith only [C₀,Cg₀,bR]
  have RR (i j : Ix3) : R i j≤B := by
    have a : R i j≤∑ l : Ix3,R i l :=
      Finset.single_le_sum (fun l _=>R₀ i l) (Finset.mem_univ j)
    have b : (∑ l : Ix3,R i l)≤∑ k : Ix3,∑ l : Ix3,R k l :=
      Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>R₀ k l)) (Finset.mem_univ i)
    dsimp only [B]
    linarith only [a,b,C₀,Cg₀,Cs₀]
  have small : closedBall z d⊆U := closedBall_subset_closedBall (by linarith only [d₀])
  have inc : ball z (2*d)⊆Ω := ball_subset_ball (by linarith only [d₀])
  have smallO : closedBall z d⊆Ω := small.trans (closedBall_subset_ball (by linarith only [d₀]))
  have widen {T : ℝ} {w : SpaceModel→ℝ} (b : T≤B)
      (h : ActualGraphLocalScalarHolderBound U α T w) :
      ActualGraphLocalScalarHolderBound (closedBall z d) α B w :=
    actualGraph_Holder_local_mono_constant _ α _ _ b w (actualGraph_local_Holder_mono_domain _ _ small α T w h)
  have Sg : EqOn S (fun x=>G' x+actualGraphAffineSlopeSource A Q (fun j=>actualGraphAxisDerivative j v) x) Ω := by
    have e := ActualGraphFullJetExpr.commutedAffineSource_eval F G I hI Ω O o u jO uC f g
    have q := ActualGraphFullJetExpr.wordFull_eval G I hI Ω O o u jO uC g
    intro x hx
    have q' : G' x=actualGraphIteratedAxisDerivative I (G∘X) x := q hx
    change S x=G' x+actualGraphAffineSlopeSource A Q (fun j=>actualGraphAxisDerivative j v) x
    rw [q']
    exact e hx
  have sH' := actualGraph_Holder_local_congr _ _ _ _ _
      (widen CRs sH) (fun x hx=>Sg (smallO hx))
  have aC (i j : Ix3) : ContDiffOn ℝ 1 (fun y=>A y i j) (ball z (2*d)) :=
    (((ActualGraphFullJetExpr.partial_smooth (F i) (0,0,endUnitAxis j) O o (f i)).of_le (by simp)).comp xC jO).mono inc
  have cC (i : Ix3) : ContDiffOn ℝ 1 (Q i) (ball z (2*d)) :=
    ((ActualGraphFullJetExpr.lower (F i) I).eval_regular Ω O I.length 1 u
      (ActualGraphFullJetExpr.lower_order (F i) I hI) jO uC xC
      (ActualGraphFullJetExpr.lower_smooth (F i) I O o (f i))).mono inc
  have vC : ContDiffOn ℝ 1 v (ball z (2*d)) :=
    (actualGraph_original_axis_word_regular Ω I u 1 uC).mono inc
  have weak' (φ : SpaceModel→ℝ) (hφ : SmoothLocalTest ⟨ball z d,isOpen_ball⟩ φ) :=
    actualGraph_original_nonlinear_all_word_weak_affine Ω O o F G u I hI uC jO f g weak φ
      ⟨hφ.1,hφ.2.1,hφ.2.2.trans (ball_subset_ball (by linarith only [d₀]))⟩
  exact actualGraph_affine_actual_weak_with_scalar_source_Holder_Hessian z d ell α B d₀ ell₀ α₀ α₁ B₀
    A Q v G' aC cC vC sym elliptic weak' (widen CR (H I (Nat.le_succ _)))
    (fun j=>widen CR (H (j::I) (by simp))) (fun i j=>widen (RR i j) (RH i j))
    (actualGraph_Holder_local_mono_constant _ α _ _ CRg _ gH) sH'

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_nonlinear_same_top_word_has_Holder_Hessian
