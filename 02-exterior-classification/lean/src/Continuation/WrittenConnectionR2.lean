import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL
import GEODESIC_ACTUAL_CHART_CONE_R2
import C30RLead14PhysicalVerticalPressureR2

namespace EMClassification.Tod4
open Set Filter Matrix ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem c30rLead14_written_finite_smooth_sum
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Type*}
    (O : Set E) (S : Finset I) (f : I→E→F)
    (h : ∀ i∈S,ContDiffOn ℝ ∞ (f i) O) :
    ContDiffOn ℝ ∞ (fun x=>∑ i∈S,f i x) O := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:F)))
  | @insert a J aJ ih =>
    simp only [Finset.sum_insert aJ]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))

private theorem c30rLead14_written_smooth_scale {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set SpaceTimeModel}
    {f : SpaceTimeModel→ℝ} (h : ContDiffOn ℝ ∞ f O) (a : F) :
    ContDiffOn ℝ ∞ (fun x=>f x • a) O := h.smul contDiffOn_const

theorem c30rLead14_written_same_actual_LeviCivita_smooth
    (G : Cov2) (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (S : ∀ i l,ContDiffOn ℝ ∞ (fun y=>G y i l) O)
    (D : ∀ y∈O,(G y).det≠0) :
    ContDiffOn ℝ ∞ (chartB G) O ∧
    (∀ a i j,ContDiffOn ℝ ∞ (fun y=>christoffel G y a i j) O) ∧
    ContDiffOn ℝ ∞ (chartGamma G) O := by
  have B : ContDiffOn ℝ ∞ (chartB G) O := by
    unfold chartB
    apply c30rLead14_written_finite_smooth_sum
    intro i _
    apply c30rLead14_written_finite_smooth_sum
    intro j _
    exact c30rLead14_written_smooth_scale (S i j) _
  have P (i j k : Ix4) : ContDiffOn ℝ ∞ (fun y=>chartPartial (fun z=>G z i j) y k) O := by
    let L : (SpaceTimeModel→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ (eAxis k)
    exact L.contDiff.contDiffOn.comp ((S i j).fderiv_of_isOpen Oo (by simp)) (fun _ _=>mem_univ _)
  have C (a i j : Ix4) : ContDiffOn ℝ ∞ (fun y=>christoffel G y a i j) O := by
    have r : ContDiffOn ℝ ∞ (fun y=>∑ b : Ix4, ((G y)⁻¹) a b *
      (chartPartial (fun z=>G z b j) y i+chartPartial (fun z=>G z b i) y j-
        chartPartial (fun z=>G z i j) y b)) O := by
      apply c30rLead14_written_finite_smooth_sum
      intro b _
      exact (actualMatrix_inverse_coefficient_contDiffOn O G S D a b).mul
        (((P b j i).add (P b i j)).sub (P i j b))
    exact r.div contDiffOn_const (fun _ _=>by norm_num)
  refine ⟨B,C,?_⟩
  unfold chartGamma
  apply c30rLead14_written_finite_smooth_sum
  intro a _
  apply c30rLead14_written_finite_smooth_sum
  intro i _
  apply c30rLead14_written_finite_smooth_sum
  intro j _
  exact c30rLead14_written_smooth_scale (C a i j) _

theorem c30rLead14_written_symm_of_same_matrix
    (G : Cov2) (x u v : SpaceTimeModel) (S : ∀ i l,G x i l=G x l i) :
    chartB G x u v=chartB G x v u := by
  rw [chartB_eval,chartB_eval,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [S i j]
  ring

theorem c30rLead14_written_actual_connections_and_spray
    (G : Cov2) (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (S : ∀ i l,ContDiffOn ℝ ∞ (fun y=>G y i l) O)
    (D : ∀ y∈O,(G y).det≠0) (sym : ∀ y i l,G y i l=G y l i) :
    RegularWrittenMetric G O ∧ RegularSpray G O ∧
    ∀ x∈O,MetricConnectionAt G x := by
  obtain ⟨BS,CS,GS⟩ := c30rLead14_written_same_actual_LeviCivita_smooth G O Oo S D
  have M (x : SpaceTimeModel) (X : x∈O) : MetricJetAt G x :=
    fun i l=>((S i l).contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp)
  have B2 (x : SpaceTimeModel) (X : x∈O) : ContDiffAt ℝ (1+1) (chartB G) x :=
    (BS.contDiffAt (Oo.mem_nhds X)).of_le (by simp)
  have sy (x u v : SpaceTimeModel) : chartB G x u v=chartB G x v u :=
    c30rLead14_written_symm_of_same_matrix G x u v (sym x)
  refine ⟨fun x X=>⟨M x X,D x X,sy x⟩,?_,?_⟩
  · let U := (Prod.fst : GeodesicState→SpaceTimeModel) ⁻¹' O
    let A (z : GeodesicState) (a : Ix4) := -(∑ i,∑ j,christoffel G z.1 a i j*z.2 i*z.2 j)
    have v (i : Ix4) : ContDiffOn ℝ ∞ (fun z : GeodesicState=>z.2 i) U := by
      let L : SpaceTimeModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix4=>ℝ) i
      exact (L.contDiff.comp contDiff_snd).contDiffOn
    have c (i l a : Ix4) : ContDiffOn ℝ ∞ (fun z : GeodesicState=>christoffel G z.1 i l a) U :=
      (CS i l a).comp contDiff_fst.contDiffOn (fun _ h=>h)
    have aS : ContDiffOn ℝ ∞ A U := by
      apply contDiffOn_pi.mpr
      intro a
      unfold A
      apply ContDiffOn.neg
      apply c30rLead14_written_finite_smooth_sum
      intro i _
      apply c30rLead14_written_finite_smooth_sum
      intro j _
      exact ((c a i j).mul (v i)).mul (v j)
    let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Ix4=>ℝ)).symm.toContinuousLinearMap
    have acc : ContDiffOn ℝ ∞ (fun z=>E (A z)) U :=
      E.contDiff.contDiffOn.comp aS (fun _ _=>mem_univ _)
    have gS : ContDiffOn ℝ ∞ (geodesicField G) U := contDiff_snd.contDiffOn.prodMk acc
    intro x X
    exact ((gS.contDiffAt ((Oo.preimage continuous_fst).mem_nhds (show x∈U from X)))).of_le (by simp)
  · intro x X
    refine ⟨B2 x X,(GS.contDiffAt (Oo.mem_nhds X)).differentiableAt (by simp),sy x,?_,?_⟩
    · intro a b
      apply chartGamma_symm
      intro i j k
      rw [show (fun q=>G q i j)=(fun q=>G q j i) from funext (fun q=>sym q i j)]
    · filter_upwards [Oo.eventually_mem X] with y Y
      intro d a b
      rw [chart_metric_diff_eq (M y Y) ((B2 y Y).differentiableAt (by decide))]
      exact chartGamma_compatible (D y Y) sym (sy y) d a b

/-- Causal orthogonality in exactly the physical Lorentz form, including
null directions. This works on the same continuous coordinate space
used by the regraph and supplies its geodesic cone, not an auxiliary metric. -/
theorem c30rLead14_minkowski_causal_perp_written (k v : SpaceTimeModel)
    (k0 : k≠0) (C : graphMinkowskiPair k k≤0)
    (P : graphMinkowskiPair k v=0) : 0≤graphMinkowskiPair v v := by
  have row (a b : SpaceTimeModel) :
      graphMinkowskiPair a b= -(a 0*b 0)+(a 1*b 1+a 2*b 2+a 3*b 3) := by
    unfold graphMinkowskiPair
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    have h₁ : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
    have h₂ : (Fin.succ (0 : Fin 2)).succ = (2 : Fin 4) := rfl
    have h₃ : (Fin.succ (0 : Fin 1)).succ.succ = (3 : Fin 4) := rfl
    rw [h₁,h₂,h₃]
    ring
  rw [row] at C P ⊢
  have ks : (k 1)^2+(k 2)^2+(k 3)^2≤(k 0)^2 := by nlinarith only [C]
  have kv : k 1*v 1+k 2*v 2+k 3*v 3=k 0*v 0 := by linarith only [P]
  have kt : k 0≠0 := by
    intro h
    rw [h] at ks
    have h₁ : k 1=0 := by nlinarith only [ks,sq_nonneg (k 2),sq_nonneg (k 3)]
    have h₂ : k 2=0 := by nlinarith only [ks,sq_nonneg (k 1),sq_nonneg (k 3)]
    have h₃ : k 3=0 := by nlinarith only [ks,sq_nonneg (k 1),sq_nonneg (k 2)]
    apply k0
    ext i
    change k i=0
    fin_cases i <;> assumption
  have cauchy : (k 1*v 1+k 2*v 2+k 3*v 3)^2≤
      ((k 1)^2+(k 2)^2+(k 3)^2)*((v 1)^2+(v 2)^2+(v 3)^2) := by
    nlinarith only [sq_nonneg (k 1*v 2-k 2*v 1),sq_nonneg (k 1*v 3-k 3*v 1),sq_nonneg (k 2*v 3-k 3*v 2)]
  rw [kv,mul_pow] at cauchy
  have vp : 0≤(v 1)^2+(v 2)^2+(v 3)^2 := by positivity
  have bound := cauchy.trans (mul_le_mul_of_nonneg_right ks vp)
  have final : (v 0)^2≤(v 1)^2+(v 2)^2+(v 3)^2 := by
    by_contra! bad
    exact (not_lt_of_ge bound) (mul_lt_mul_of_pos_left bad (sq_pos_of_ne_zero kt))
  nlinarith only [final]

theorem c30rLead14_real_lorentz_coefficients_pay_their_own_geodesic_cone
    (G : Cov2) (O : Set SpaceTimeModel) (Oo : IsOpen O)
    (S : ∀ i l,ContDiffOn ℝ ∞ (fun y=>G y i l) O)
    (D : ∀ y∈O,(G y).det≠0) (sym : ∀ y i l,G y i l=G y l i)
    (F : ∀ y∈O,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB G y a b=graphMinkowskiPair (J a) (J b))
    (V : SpaceTimeModel→SpaceTimeModel) (VC : ContinuousOn V O)
    (VT : ∀ y∈O,chartB G y (V y) (V y)<0) :
    ChartCone G O V ∧ (∀ x∈O,MetricConnectionAt G x) := by
  obtain ⟨m,s,c⟩ := c30rLead14_written_actual_connections_and_spray G O Oo S D sym
  refine ⟨⟨m,s,VC,VT,?_⟩,c⟩
  intro y Y k v k0 C P
  obtain ⟨J,E⟩ := F y Y
  rw [E] at C P ⊢
  have n : J k≠0 := fun eq=>k0 (J.injective (eq.trans J.map_zero.symm))
  exact c30rLead14_minkowski_causal_perp_written (J k) (J v) n C P

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_real_lorentz_coefficients_pay_their_own_geodesic_cone
