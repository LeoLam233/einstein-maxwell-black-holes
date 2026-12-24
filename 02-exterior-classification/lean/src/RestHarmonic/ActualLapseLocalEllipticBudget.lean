import integration_tod3.RestActualLapseCompactEllipticity

/-! Real local ellipticity and drift prices for comparison on
the original lapse's physical coordinate balls. The prices are
produced by continuity of the actual coefficient slots. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Matrix
open scoped Topology BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_lapse_coefficients_pay_local_uniform_ellipticity_and_drift
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : SpaceModel→Ix3→ℝ) (p : SpaceModel)
    (AC : ∀ i j,ContinuousAt (fun z=>A z i j) p)
    (bC : ∀ i,ContinuousAt (fun z=>b z i) p)
    (AP : ∀ u : Ix3→ℝ,u≠0→0<spinPhysicalQuadratic (A p) u) :
    ∃ r k B : ℝ,0<r ∧ 0<k ∧
      (∀ z∈Metric.ball p r,∀ v : SpaceModel,k*‖v‖^2≤spinPhysicalQuadratic (A z) (fun i=>v i)) ∧
      ∀ z∈Metric.ball p r,∀ y∈Metric.ball p r,
        (∑ i : Ix3,A z i i)+(∑ i : Ix3,b z i*(z i-y i))≤B := by
  classical
  obtain ⟨m,m0,M⟩ := rest_mass_actual_positive_matrix_has_uniform_quadratic_constant (A p) AP
  let ε := m/18
  have ε0 : 0<ε := by dsimp [ε]; positivity
  have H (i j : Ix3) : ∀ᶠ z in 𝓝 p,|A p i j-A z i j|<ε := by
    have D : ContinuousAt (fun z=>|A p i j-A z i j|) p := (continuousAt_const.sub (AC i j)).abs
    have h : |A p i j-A p i j|<ε := by simpa only [sub_self,abs_zero] using ε0
    exact D.eventually (Iio_mem_nhds h)
  have HS (s : Finset (Ix3×Ix3)) :
      ∀ᶠ z in 𝓝 p,∀ ij∈s,|A p ij.1 ij.2-A z ij.1 ij.2|<ε := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert ij s ni ih =>
      filter_upwards [H ij.1 ij.2,ih] with z zh zs
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl|uS
      · exact zh
      · exact zs u uS
  have NH : ∀ᶠ z in 𝓝 p,∀ i j,|A p i j-A z i j|<ε :=
    (HS Finset.univ).mono (fun _ H' i j=>H' (i,j) (Finset.mem_univ _))
  obtain ⟨r,r0,hR⟩ := Metric.mem_nhds_iff.mp NH
  let f := fun q : SpaceModel×SpaceModel=>
    (∑ i : Ix3,A q.1 i i)+(∑ i : Ix3,b q.1 i*(q.1 i-q.2 i))
  have FC : ContinuousAt f (p,p) := by
    have pf : ContinuousAt (Prod.fst : SpaceModel×SpaceModel→SpaceModel) (p,p) :=
      continuous_fst.continuousAt
    have ps : ContinuousAt (Prod.snd : SpaceModel×SpaceModel→SpaceModel) (p,p) :=
      continuous_snd.continuousAt
    have EA (i : Ix3) : ContinuousAt (fun q : SpaceModel×SpaceModel=>A q.1 i i) (p,p) :=
      show ContinuousAt ((fun z : SpaceModel=>A z i i) ∘ Prod.fst) (p,p) from (AC i i).comp pf
    have EB (i : Ix3) : ContinuousAt (fun q : SpaceModel×SpaceModel=>b q.1 i) (p,p) :=
      show ContinuousAt ((fun z : SpaceModel=>b z i) ∘ Prod.fst) (p,p) from (bC i).comp pf
    have C (i : Ix3) : Continuous (fun z : SpaceModel=>z i) :=
      (PiLp.proj 2 (fun _ : Ix3=>ℝ) i : SpaceModel→L[ℝ]ℝ).continuous
    have F₁ (i : Ix3) : ContinuousAt (fun q : SpaceModel×SpaceModel=>q.1 i) (p,p) :=
      (C i).continuousAt.comp pf
    have F₂ (i : Ix3) : ContinuousAt (fun q : SpaceModel×SpaceModel=>q.2 i) (p,p) :=
      (C i).continuousAt.comp ps
    unfold f
    simp only [Fin.sum_univ_three]
    exact (((EA 0).add (EA 1)).add (EA 2)).add
      ((((EB 0).mul ((F₁ 0).sub (F₂ 0))).add ((EB 1).mul ((F₁ 1).sub (F₂ 1)))).add
        ((EB 2).mul ((F₁ 2).sub (F₂ 2))))
  let B := |f (p,p)|+1
  have hB : f (p,p)<B := (le_abs_self _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨S,S0,BS⟩ := Metric.mem_nhds_iff.mp (FC.eventually (Iio_mem_nhds hB))
  let t := min r S
  have t0 : 0<t := lt_min r0 S0
  refine ⟨t,m/2,B,t0,half_pos m0,?_,?_⟩
  · intro z hz v
    have zr : z∈Metric.ball p r := Metric.mem_ball.mpr
      ((Metric.mem_ball.mp hz).trans_le (min_le_left r S))
    have E := rest_mass_actual_quadratic_perturbation_from_true_three_slots (A p) (A z)
      ε ε0.le (fun i j=>(hR zr i j).le) v
    have R : 9*ε*‖v‖^2=(m/2)*‖v‖^2 := by unfold ε; ring
    rw [R] at E
    linarith only [M v,E]
  · intro z hz y hy
    have T : (z,y)∈Metric.ball (p,p) S := by
      rw [Metric.mem_ball,Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp hz).trans_le (min_le_right r S),
        (Metric.mem_ball.mp hy).trans_le (min_le_right r S)⟩
    exact (BS T).le

#print axioms rest_mass_actual_lapse_coefficients_pay_local_uniform_ellipticity_and_drift
end
end EMClassification.Tod3.RestHarmonic
