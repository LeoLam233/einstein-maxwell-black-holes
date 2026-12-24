import TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_C2_CORE_R5
import TOD4_GRAPH_APPENDIX_ACTUAL_QUASILINEAR_C1_H2

/-! The original graph starts only Lipschitz. Its bounded physical
jet chords produce C¹,α and nine weak H² slots; the same graph's
nonlinear divergence form then gives ordinary C² locally. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

theorem actualGraph_true_C1_continuous_display
    (Ω : Opens SpaceModel) (u : SpaceModel→ℝ) (h : ContDiffOn ℝ 1 u Ω) :
    ContinuousOn (actualGraphFullJetDisplay u) Ω := by
  have D : ContinuousOn (fderiv ℝ u) Ω :=
    (contDiffOn_zero.mp ((h.fderiv_of_isOpen Ω.isOpen (by simp)) :
      ContDiffOn ℝ 0 (fderiv ℝ u) Ω))
  unfold actualGraphFullJetDisplay
  have H : Continuous horizonWrittenDualVector := by
    unfold horizonWrittenDualVector
    exact (PiLp.continuous_toLp 2 (fun _ : Ix3=>ℝ)).comp
      (continuous_pi (fun i=> (ContinuousLinearMap.apply ℝ ℝ ((EuclideanSpace.basisFun Ix3 ℝ) i)).continuous))
  exact continuousOn_id.prodMk (h.continuousOn.prodMk (H.comp_continuousOn D))

set_option maxHeartbeats 1900000 in
theorem actualGraph_quasilinear_same_weak_solution_is_C2
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (u : SpaceModel→ℝ) (L : NNReal) (hu : LipschitzWith L u)
    (z : SpaceModel) (R d ell0 : ℝ) (hR : 0<R) (hr : R≤1) (hD : 3*R<d) (he : 0<ell0)
    (K : Set ActualGraphFullJet) (hK : IsCompact K)
    (hf : ∀ i a,a∈K→DifferentiableAt ℝ (F i) a) (hfD : ∀ i,ContinuousOn (fderiv ℝ (F i)) K)
    (hg : ∀ a,a∈K→DifferentiableAt ℝ G a) (hgD : ContinuousOn (fderiv ℝ G) K)
    (ell : ∀ a∈K,∀ v : SpaceModel,ell0*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (F i) a (0,0,endUnitAxis j)*v j)*v i)
    (seg : ∀ k : Ix3,∀ h : ℝ,0 < |h|→|h|<R→
      ∀ᵐ x ∂(volume : Measure SpaceModel),x∈closedBall z (2*R) →
        ∀ t∈Icc (0:ℝ) 1,actualGraphOriginalChord u (endUnitAxis k) h x t∈K)
    (hF : ∀ i,IntegrableOn (fun x=>F i (actualGraphFullJetDisplay u x)) (closedBall z d) volume)
    (hG : IntegrableOn (fun x=>G (actualGraphFullJetDisplay u x)) (closedBall z d) volume)
    (weak : ∀ φ : SpaceModel→ℝ,ContDiff ℝ ∞ φ → tsupport φ⊆ball z d →
      (∫ x,stationaryGraphWeakIntegrand (fun x i=>F i (actualGraphFullJetDisplay u x))
        (fun x=>G (actualGraphFullJetDisplay u x)) φ x)=0)
    (O : Set ActualGraphFullJet) (oO : IsOpen O)
    (fC : ∀ i,ContDiffOn ℝ 2 (F i) O) (gC : ContDiffOn ℝ 1 G O)
    (jO : actualGraphFullJetDisplay u z∈O)
    (sym : ∀ a∈O,∀ i j,fderiv ℝ (F i) a (0,0,endUnitAxis j)=fderiv ℝ (F j) a (0,0,endUnitAxis i))
    (pos : ∀ a∈O,∀ q : Tangent,q≠0→0<spinPhysicalQuadratic
      (fun i j=>fderiv ℝ (F i) a (0,0,endUnitAxis j)) q) :
    ∃ ρ>0,ContDiffOn ℝ 2 u (ball z ρ) := by
  let J := actualGraphFullJetDisplay u
  let v := fun j x=>fderiv ℝ u x (endUnitAxis j)
  obtain ⟨⟨α,C,α₀,α₁,C₀,V,DV,HV⟩,E,_E₀,W,_nW,dW⟩ :=
    actualGraph_quasilinear_local_C1_and_H2 F G u L hu z R d ell0 hR hr hD he K hK hf hfD hg hgD
      ell seg hF hG weak
  let R₀ := R/8
  have R₀p : 0<R₀ := by dsimp [R₀]; positivity
  let Ω := actualGraphAffineBall z R₀
  let U := actualGraphAffineBall z (R/2)
  obtain ⟨uC,iu,iv,iw,du,dw⟩ :=
    actualGraph_material_ball_C1_and_H2_slots z R hR u L hu α C α₀ V DV HV W dW
  obtain ⟨_,rv,_,_⟩ := actualGraph_assembled_local_C1_Holder_reads U u V α C α₀ DV HV
  have a₁ : R₀< R/2 := by dsimp [R₀]; linarith only [hR]
  have a₂ : R₀≤1/2 := by dsimp [R₀]; linarith only [hr]
  obtain ⟨B,B₀,bH⟩ := actualGraph_actual_lipschitz_on_closed_ball_Holder z R₀ a₂ u α α₀ α₁.le L hu
  let S := B+C+(L:ℝ)
  have S₀ : 0≤S := add_nonneg (add_nonneg B₀ C₀) L.coe_nonneg
  have HB : ActualGraphLocalScalarHolderBound Ω α S u :=
    actualGraph_Holder_local_mono_constant Ω α B S (by dsimp [S]; linarith only [C₀,L.coe_nonneg]) u
      (actualGraph_local_Holder_mono_domain Ω _ ball_subset_closedBall α B u bH)
  have sv (j : Ix3) : ActualGraphLocalScalarHolderBound Ω α S (v j) := by
    have aj : ‖endUnitAxis j‖=1 := by
      rw [endUnitAxis_basis]
      exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one j
    have leL (x : SpaceModel) : |v j x|≤(L:ℝ) := by
      rw [←Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ u x) (endUnitAxis j)).trans
        (by rw [aj,mul_one]; exact norm_fderiv_le_of_lipschitz ℝ hu)
    refine ⟨fun x _=> (leL x).trans (by dsimp [S]; linarith only [B₀,C₀]),?_⟩
    intro x hx y hy
    have i : (Ω : Set SpaceModel)⊆U := ball_subset_ball a₁.le
    change |fderiv ℝ u x (endUnitAxis j)-fderiv ℝ u y (endUnitAxis j)|≤_
    rw [rv x (i hx) j,rv y (i hy) j,←dist_eq_norm]
    exact (HV x (i hx) y (i hy) j).trans
      (mul_le_mul_of_nonneg_right (by dsimp [S]; linarith only [B₀,L.coe_nonneg]) (Real.rpow_nonneg dist_nonneg _))
  have JC := actualGraph_true_C1_continuous_display Ω u uC
  obtain ⟨a,a₀,aO⟩ := Metric.isOpen_iff.mp oO (J z) jO
  let b := a/2
  have b₀ : 0<b := half_pos a₀
  have bo : closedBall (J z) b⊆O := (closedBall_subset_ball (half_lt_self a₀)).trans aO
  have Jz : ContinuousAt J z := JC.continuousAt (Ω.isOpen.mem_nhds (mem_ball_self R₀p))
  have UJ : ∀ᶠ x in 𝓝 z,J x∈ball (J z) (b/2) :=
    Jz.eventually (isOpen_ball.mem_nhds (mem_ball_self (half_pos b₀)))
  obtain ⟨ρ,ρ₀,ρJ⟩ := Metric.mem_nhds_iff.mp UJ
  let r := min (ρ/2) (R₀/2)
  have rp : 0<r := lt_min (half_pos ρ₀) (half_pos R₀p)
  have rr₁ : r≤1/2 := (min_le_right _ _).trans ((half_le_self R₀p.le).trans a₂)
  have rr₀ : r<R₀ := (min_le_right _ _).trans_lt (half_lt_self R₀p)
  have ja (x : SpaceModel) (hx : x∈closedBall z r) : J x∈closedBall (J z) (b/2) :=
    ball_subset_closedBall (ρJ (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self ρ₀)) hx))
  have jFine (x : SpaceModel) (hx : x∈ball z r) : J x∈O :=
    bo (closedBall_subset_closedBall (half_le_self b₀.le) (ja x (ball_subset_closedBall hx)))
  refine ⟨r/2,half_pos rp,?_⟩
  exact actualGraph_same_material_nonlinear_C2 z R₀ r α S rp rr₀ rr₁ α₀ α₁ S₀ u
    (fun i j x=>W i j x) hu.continuous F G O oO (J z) b b₀ bo fC gC ja
    (JC.mono (closedBall_subset_ball rr₀)) HB sv iu iv iw du dw
    (fun x hx=>sym _ (jFine x hx)) (fun x hx=>pos _ (jFine x hx))
    (fun φ hφ=>weak φ hφ.1 (hφ.2.2.trans (ball_subset_ball (by dsimp [R₀] at rr₀; linarith only [rr₀,hD,hR]))))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_C1_continuous_display
#print axioms EMClassification.Tod4.actualGraph_quasilinear_same_weak_solution_is_C2
