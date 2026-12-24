import TOD4_GRAPH_APPENDIX_ACTUAL_GENERAL_ORDER_GAIN_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_AXIS_SMOOTH_RECOMPOSE_R2

/-! Ordinary smoothness of the same quasilinear maximal graph.
The finite-order radius is local to each point and order, while
the conclusion uses the original fixed open domain. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

def ActualGraphLocalWordHolder (u : SpaceModel→ℝ) (n : ℕ) (z : SpaceModel) : Prop :=
  ∃ R>0,∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧ ∀ I : List Ix3,I.length≤n→
    ActualGraphLocalScalarHolderBound (closedBall z R) α C (actualGraphIteratedAxisDerivative I u)

set_option maxHeartbeats 2600000 in
theorem actualGraph_original_quasilinear_smooth_with_same_weak_law
    (Ω : Opens SpaceModel) (O : Set ActualGraphFullJet) (o : IsOpen O)
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (u : SpaceModel→ℝ) (base : ContDiffOn ℝ 2 u Ω)
    (baseH : ∀ z∈Ω,ActualGraphLocalWordHolder u 2 z)
    (J : MapsTo (actualGraphFullJetDisplay u) Ω O)
    (f : ∀ i,ContDiffOn ℝ ∞ (F i) O) (g : ContDiffOn ℝ ∞ G O)
    (sym : ∀ x∈Ω,∀ i j,
      actualGraphJetLeadingMatrix F (actualGraphFullJetDisplay u) x i j=
      actualGraphJetLeadingMatrix F (actualGraphFullJetDisplay u) x j i)
    (ell : ℝ) (ell₀ : 0<ell)
    (E : ∀ x∈Ω,∀ v : SpaceModel,ell*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,actualGraphJetLeadingMatrix F (actualGraphFullJetDisplay u) x i j*v j)*v i)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
      (∫ x,stationaryGraphWeakIntegrand (fun x i=>F i (actualGraphFullJetDisplay u x))
        (G∘actualGraphFullJetDisplay u) φ x)=0) :
    ContDiffOn ℝ ∞ u Ω := by
  have e12 : ((1:WithTop ENat)+1)=2 := by norm_num
  let X := actualGraphFullJetDisplay u
  have Xc := (actualGraph_true_jet_C1_of_original_C2 Ω u base).continuousOn
  have inductionStep (n : ℕ)
      (uc : ContDiffOn ℝ ((n:WithTop ENat)+2) u Ω)
      (uh : ∀ z∈Ω,ActualGraphLocalWordHolder u (n+2) z) :
      ∀ z∈Ω,∀ I : List Ix3,I.length=n+1→∃ ρ>0,∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧
        ContDiffOn ℝ 2 (actualGraphIteratedAxisDerivative I u) (ball z ρ) ∧
        ∀ i j,ActualGraphLocalScalarHolderBound (ball z ρ) α C
          (actualGraphIteratedAxisDerivative (i::j::I) u) := by
    intro z hz I hI
    obtain ⟨R,R₀,α,C,α₀,α₁,C₀,H⟩ := uh z hz
    let xc := Xc.continuousAt (Ω.isOpen.mem_nhds hz)
    obtain ⟨ρ,ρ₀,ρK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (J hz))
    let K := closedBall (X z) ρ
    obtain ⟨r,r₀,rK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem (Ω.isOpen.mem_nhds hz) (xc.eventually (closedBall_mem_nhds (X z) ρ₀)))
    let d := min (r/4) (min (R/4) (1/8))
    have d₀ : 0<d := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have dr : 3*d≤r := by
      have e : d≤r/4 := min_le_left _ _
      linarith only [e,r₀]
    have dR : 2*d≤R := by
      have e : d≤R/4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [e,R₀]
    have d₁ : 2*d≤1/2 := by
      have e : d≤1/8 := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [e]
    have e₂ : 2*d≤3*d := by linarith only [d₀]
    have od : ball z (3*d)⊆Ω := fun x hx=>(rK (closedBall_subset_closedBall dr (ball_subset_closedBall hx))).1
    have jK : MapsTo X (closedBall z (2*d)) K := fun y hy=>(rK
      (closedBall_subset_closedBall (e₂.trans dr) hy)).2
    have dc : closedBall z d⊆Ω := fun x hx=>(rK (closedBall_subset_closedBall (by
      linarith only [d₀,dr]) hx)).1
    have uC' : ContDiffOn ℝ ((I.length:WithTop ENat)+1) u (ball z (3*d)) := by
      rw [hI,Nat.cast_succ]
      simpa only [add_assoc,e12] using uc.mono od
    have hh (I' : List Ix3) (l : I'.length≤I.length+1) :
        ActualGraphLocalScalarHolderBound (closedBall z (2*d)) α C (actualGraphIteratedAxisDerivative I' u) := by
      rw [hI] at l
      exact actualGraph_local_Holder_mono_domain _ _ (closedBall_subset_closedBall dR) α C _ (H I' l)
    have W (φ : SpaceModel→ℝ) (hφ : SmoothLocalTest ⟨ball z (3*d),isOpen_ball⟩ φ) :=
      weak φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans od⟩
    obtain ⟨s,s₀,D,D₀,vc,vH⟩ := actualGraph_nonlinear_same_top_word_has_Holder_Hessian z d α C ell
      d₀ d₁ α₀ α₁ C₀ ell₀ u I (by rintro rfl; simp at hI) uC' O K o (isCompact_closedBall _ _)
      (convex_closedBall _ _) ρK (fun y hy=>J (od hy)) jK F G f g (fun y hy=>sym y (dc hy))
      (fun y hy=>E y (dc hy)) W hh
    exact ⟨s,s₀,α,D,α₀,α₁,D₀,vc,vH⟩
  have all (n : ℕ) : ContDiffOn ℝ ((n:WithTop ENat)+2) u Ω ∧
      ∀ z∈Ω,ActualGraphLocalWordHolder u (n+2) z := by
    induction n with
    | zero => exact ⟨base,baseH⟩
    | succ n ih =>
      have gain := inductionStep n ih.1 ih.2
      constructor
      · apply actualGraph_all_top_axis_words_return_two_orders Ω (n+1) u
        · simpa only [Nat.cast_succ,add_assoc,e12] using ih.1
        · intro I hI z hz
          obtain ⟨ρ,ρ₀,α,C,_,_,_,c,_⟩ := gain z hz I hI
          exact (c.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self ρ₀))).contDiffWithinAt
      · intro z hz
        obtain ⟨R,R₀,α,C,α₀,α₁,C₀,H⟩ := ih.2 z hz
        obtain ⟨ρ,ρ₀,_,_,β,B,β₀,β₁,B₀,BB⟩ := actualGraph_actual_word_common_local_Holder z R R₀ (n+1+2) u
          (fun I hI=>by
            by_cases h : I.length≤n+2
            · exact ⟨R,R₀,α,C,α₀,α₁,C₀,H I h⟩
            · cases I with
              | nil => exact (h (Nat.zero_le _)).elim
              | cons i J =>
                cases J with
                | nil => exact (h (by simp)).elim
                | cons j J =>
                  have l : J.length=n+1 := by
                    simp only [List.length_cons] at h hI
                    omega
                  obtain ⟨d,d₀,γ,D,γ₀,γ₁,D₀,_,DH⟩ := gain z hz J l
                  exact ⟨d/2,half_pos d₀,γ,D,γ₀,γ₁,D₀,actualGraph_local_Holder_mono_domain _ _
                    (closedBall_subset_ball (half_lt_self d₀)) γ D _ (DH i j)⟩)
        exact ⟨ρ,ρ₀,β,B,β₀,β₁,B₀,BB⟩
  rw [contDiffOn_infty]
  intro n
  exact (all n).1.of_le (self_le_add_right _ _)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_original_quasilinear_smooth_with_same_weak_law
