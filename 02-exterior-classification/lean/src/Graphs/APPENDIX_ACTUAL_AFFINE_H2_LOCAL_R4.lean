import TOD4_GRAPH_APPENDIX_ACTUAL_AFFINE_JET_MODEL_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_C1_GERM_EXTENSION_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_C1_H2
import TOD4_GRAPH_APPENDIX_ACTUAL_READ_C1_SLOPES_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_JET_SOURCE_INTEGRABLE_R3
import TOD6_HORIZON_APPENDIX_ACTUAL_JET_CHORD
import TOD6_HORIZON_APPENDIX_SAME_FULL_JET_DISPLAY_R2

/-! A local C¹ solution of the same elliptic affine weak row
has genuine C¹,α and tested L² Hessian after one compact
extension. The weak law and the jets on the smaller ball
are exactly those of the original derivative graph. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

set_option maxHeartbeats 1950000 in
theorem actualGraph_local_affine_original_graph_C1_H2
    (z : SpaceModel) (d ell : ℝ) (hd : 0<d) (he : 0<ell)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ) (u : SpaceModel→ℝ)
    (a : ∀ i j,ContDiffOn ℝ 1 (fun y=>A y i j) (ball z (2*d)))
    (c : ∀ i,ContDiffOn ℝ 1 (C i) (ball z (2*d)))
    (uC : ContDiffOn ℝ 1 u (ball z (2*d)))
    (E : ∀ x∈closedBall z d,∀ v : SpaceModel,ell*‖v‖^2≤
      ∑ i : Ix3,(∑ j : Ix3,A x i j*v j)*v i)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest ⟨ball z d,isOpen_ball⟩ φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C u i y)
        (fun _=>0) φ x)=0) :
    ∃ R>0,
      (∃ α B : ℝ,0<α ∧ α<1 ∧ 0≤B ∧
        ∀ x∈ball z (R/2),∀ y∈ball z (R/2),∀ i : Ix3,
          |actualGraphAxisDerivative i u x-actualGraphAxisDerivative i u y|≤B*(dist x y)^α) ∧
      let O : Opens SpaceModel := ⟨ball z (R/8),isOpen_ball⟩
      let μ := (volume : Measure SpaceModel).restrict O
      ∃ W : Ix3→Ix3→Lp ℝ 2 μ,∀ i j φ,SmoothLocalTest O φ→
        (∫ x,φ x*W i j x ∂μ)=-(∫ x,chartDirectional (endUnitAxis i) φ x*
          actualGraphAxisDerivative j u x) := by
  obtain ⟨f,fC,_,⟨L,hL⟩,B,hB,fB,same⟩ :=
    actualGraph_C1_compact_extension_on_germ z d (2*d) hd (by linarith only [hd]) u uC
  let F := actualGraphLocalAffineJetFlux A C
  let G := fun _ : ActualGraphFullJet=>(0:ℝ)
  let T := fun J : ActualGraphFullJet=>J.1
  let V := T ⁻¹' ball z (2*d)
  let K := closedBall z d ×ˢ (Icc (-B) B ×ˢ closedBall (0:SpaceModel) (3*(L:ℝ)))
  have kc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have cv : Convex ℝ K := (convex_closedBall _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _))
  have vo : IsOpen V := isOpen_ball.preimage continuous_fst
  have kv : K⊆V := fun _ hx=>closedBall_subset_ball (by linarith only [hd]) hx.1
  have FF (i : Ix3) : ContDiffOn ℝ 1 (F i) V :=
    actualGraph_original_affine_jet_regular (ball z (2*d)) A C 1 a c i
  have fd (i : Ix3) (Y : ActualGraphFullJet) (hy : Y∈K) : DifferentiableAt ℝ (F i) Y :=
    ((FF i).contDiffAt (vo.mem_nhds (kv hy))).differentiableAt one_ne_zero
  have fj (i : Ix3) : ContinuousOn (fderiv ℝ (F i)) K :=
    ((FF i).continuousOn_fderiv_of_isOpen vo (by norm_num)).mono kv
  have p (J : ActualGraphFullJet) (hJ : J∈K) (v : SpaceModel) : ell*‖v‖^2≤
      ∑ i : Ix3,(∑ j : Ix3,fderiv ℝ (F i) J (0,0,endUnitAxis j)*v j)*v i := by
    have e (i j : Ix3) : fderiv ℝ (F i) J (0,0,endUnitAxis j)=A J.1 i j :=
      actualGraph_original_affine_jet_exact_p_columns A C i j J (fd i J hJ)
    simp only [e]
    exact E J.1 hJ.1 v
  have rj (x : SpaceModel) (hx : x∈closedBall z d) : actualGraphFullJetDisplay f x∈K := by
    rw [←horizon_appendix_same_full_jet_display]
    exact ⟨hx,abs_le.mp (fB x),by
      simpa only [mem_closedBall,dist_zero_right] using horizon_appendix_actual_jet_gradient_norm f hL x⟩
  let R := min 1 (d/4)
  have hR : 0<R := lt_min zero_lt_one (by positivity)
  have hR₁ : R≤1 := min_le_left _ _
  have Rd : 3*R<d := by have b := min_le_right (1:ℝ) (d/4); linarith only [b,hd]
  have seg (k : Ix3) (h : ℝ) (_ : 0 < |h|) (h' : |h|<R) :
      ∀ᵐ x ∂(volume : Measure SpaceModel),x∈closedBall z (2*R)→
      ∀ t∈Icc (0:ℝ) 1,actualGraphOriginalChord f (endUnitAxis k) h x t∈K := by
    apply Eventually.of_forall
    intro x hx t ht
    have xp : x∈closedBall z d := closedBall_subset_closedBall (by linarith only [Rd,hR]) hx
    have xq : x+h • endUnitAxis k∈closedBall z d := by
      rw [mem_closedBall,dist_eq_norm,show x+h • endUnitAxis k-z=(x-z)+h • endUnitAxis k by abel]
      have a : ‖x-z‖≤2*R := by simpa only [mem_closedBall,dist_eq_norm] using hx
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,horizon_appendix_endUnitAxis_norm,mul_one]
      linarith only [a,h',Rd]
    apply cv.segment_subset (rj x xp) (rj _ xq)
    exact ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,rfl⟩
  have W (φ : SpaceModel→ℝ) (φc : ContDiff ℝ ∞ φ) (s : tsupport φ⊆ball z d) :
      (∫ x,stationaryGraphWeakIntegrand (fun x i=>F i (actualGraphFullJetDisplay f x))
        (fun x=>G (actualGraphFullJetDisplay f x)) φ x)=0 := by
    have t : SmoothLocalTest ⟨ball z d,isOpen_ball⟩ φ :=
      ⟨φc,(isCompact_closedBall z d).of_isClosed_subset isClosed_closure
        (s.trans ball_subset_closedBall),s⟩
    have E' (x : SpaceModel) :
        stationaryGraphWeakIntegrand (fun x i=>F i (actualGraphFullJetDisplay f x)) (fun _=>0) φ x=
        stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C u i y) (fun _=>0) φ x := by
      by_cases hx : x∈ball z d
      · have H : fderiv ℝ f x=fderiv ℝ u x := (same x (ball_subset_closedBall hx)).fderiv_eq
        simp only [stationaryGraphWeakIntegrand,F,actualGraph_original_affine_jet_reads,actualGraphOriginalAffineRow,
          actualGraphAxisDerivative,chartDirectional,H]
      · simp [stationaryGraphWeakIntegrand,fderiv_of_notMem_tsupport ℝ (fun h=>hx (s h))]
    rw [show (fun x=>stationaryGraphWeakIntegrand (fun x i=>F i (actualGraphFullJetDisplay f x))
      (fun x=>G (actualGraphFullJetDisplay f x)) φ x)=_ from funext E']
    exact weak φ t
  have Fint (i : Ix3) := actualGraph_original_jet_compose_integrableOn f fC.continuous
    (F i) K kc ((FF i).continuousOn.mono kv) z d rj
  have Gint : IntegrableOn (fun x=>G (actualGraphFullJetDisplay f x)) (closedBall z d) volume :=
    integrable_zero _ _ _
  have GC : ContinuousOn (fderiv ℝ G) K := by
    have d : fderiv ℝ G=(fun _ : ActualGraphFullJet=>(0:ActualGraphFullJet→L[ℝ]ℝ)) :=
      funext (fun J=>(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) J).fderiv)
    rw [d]
    exact continuousOn_const
  obtain ⟨⟨α,B',hα,hα₁,hB',v,vd,vH⟩,W₂⟩ :=
    actualGraph_quasilinear_local_C1_and_H2 F G f L hL z R d ell hR hR₁ Rd he K kc fd fj
      (fun _ _=>differentiableAt_const _) GC p seg Fint Gint W
  let O : Opens SpaceModel := ⟨ball z (R/2),isOpen_ball⟩
  obtain ⟨_,v' ,_,_⟩ := actualGraph_assembled_local_C1_Holder_reads O f v α B' hα vd vH
  have eqV (x : SpaceModel) (hx : x∈ball z (R/2)) (i : Ix3) : actualGraphAxisDerivative i u x=v x i := by
    have y : x∈closedBall z d := closedBall_subset_closedBall (by linarith only [Rd,hR]) (ball_subset_closedBall hx)
    have E : fderiv ℝ f x=fderiv ℝ u x := (same x y).fderiv_eq
    exact (congrArg (fun t : SpaceModel→L[ℝ]ℝ=>t (endUnitAxis i)) E).symm.trans (v' x hx i)
  refine ⟨R,hR,⟨α,B',hα,hα₁,hB',fun x hx y hy i=>by rw [eqV x hx i,eqV y hy i]; exact vH x hx y hy i⟩,?_⟩
  obtain ⟨_,_,Ww,_,Ww'⟩ := W₂
  refine ⟨Ww,?_⟩
  intro i j φ hφ
  rw [Ww' i j φ hφ]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>by
    by_cases hx : x∈ball z (R/8)
    · have h' : x∈closedBall z d := closedBall_subset_closedBall (by linarith only [Rd,hR]) (ball_subset_closedBall hx)
      exact congrArg (fun k : SpaceModel→L[ℝ]ℝ=>chartDirectional (endUnitAxis i) φ x*k (endUnitAxis j))
        (show fderiv ℝ f x=fderiv ℝ u x from (same x h').fderiv_eq)
    · have Z : chartDirectional (endUnitAxis i) φ x=0 := by
        change fderiv ℝ φ x (endUnitAxis i)=0
        rw [fderiv_of_notMem_tsupport ℝ (fun h=>hx (hφ.2.2 h))]
        rfl
      simp only [Z,zero_mul])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_local_affine_original_graph_C1_H2