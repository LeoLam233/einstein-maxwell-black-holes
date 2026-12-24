import C30RLead14AngleFrameR3
import TOD4_GRAPH_ACTUAL_OBSERVER_COVARIANT_FIRST
import TOD4_GRAPH_ACTUAL_OBSERVER_AMBIENT_SECOND_PRICE_R3
import TOD4_GRAPH_ACTUAL_OBSERVER_AMBIENT_RICCI_R6

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators
noncomputable section

/-- A positive screen is intrinsic to the given real unit observer in
the actual Lorentz form, not a moving-frame bound. -/
theorem c30rLead14_true_observer_orthogonal_screen
    (G : Cov2) (p : SpaceTimeModel) (I : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F : ∀ a b,chartB G p a b=graphMinkowskiPair (I a) (I b))
    (V w : SpaceTimeModel) (unit : chartB G p V V= -1) (orth : chartB G p V w=0) :
    0≤chartB G p w w := by
  rw [F] at unit orth ⊢
  let u := I V
  let v := I w
  let A := ∑ i : Ix3,(u i.succ)^2
  let B := ∑ i : Ix3,(v i.succ)^2
  have U : A=(u 0)^2-1 := by
    change -(u 0*u 0)+∑ i : Ix3,u i.succ*u i.succ= -1 at unit
    dsimp only [A]
    simp only [pow_two]
    linarith only [unit]
  have W : (∑ i : Ix3,u i.succ*v i.succ)=u 0*v 0 := by
    change -(u 0*v 0)+∑ i : Ix3,u i.succ*v i.succ=0 at orth
    linarith only [orth]
  have CS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Ix3=>u i.succ) (fun i : Ix3=>v i.succ)
  change (∑ i : Ix3,u i.succ*v i.succ)^2≤A*B at CS
  rw [W,mul_pow] at CS
  by_contra! bad
  have b : B<(v 0)^2 := by
    change -(v 0*v 0)+∑ i : Ix3,v i.succ*v i.succ<0 at bad
    dsimp only [B]
    simp only [pow_two]
    linarith only [bad]
  have A0 : 0≤A := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have q := (mul_le_mul_of_nonneg_left b.le A0).trans' CS
  rw [U] at q
  have nv : 0<(v 0)^2 := (Finset.sum_nonneg (fun _ _=>sq_nonneg _)).trans_lt b
  nlinarith only [q,nv]

theorem c30rLead14_written_frame_eval_eq_chart
    (G : Cov2) (p u v : SpaceTimeModel) :
    frameTwoEval (G p) u.ofLp v.ofLp=chartB G p u v := by
  rw [chartB_eval]
  unfold frameTwoEval
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- One observer and its own Lorentz frame pay all of the true frame
coordinates by the actual inverse metric and its own zeroth jet. -/
theorem c30rLead14_real_angle_controls_its_own_frame_coordinate_prices
    (G : Cov2) (p n V : SpaceTimeModel)
    (I : SpaceTimeModel≃L[ℝ]SpaceTimeModel)
    (F : ∀ a b,chartB G p a b=graphMinkowskiPair (I a) (I b))
    (D : IsUnit (G p).det) (S : (G p).transpose=G p)
    (sym : ∀ a b,chartB G p a b=chartB G p b a)
    (V₀ : chartB G p V V= -1) (e : Ix4→SpaceTimeModel) (e0 : e 0=n)
    (O : ∀ a b,chartB G p (e a) (e b)=normDFrame a b)
    (future : 0< -chartB G p n V) (C I₀ : ℝ)
    (VC : actualGraphWrittenCoordinateBound C V) (inv : ∀ i,|(G p)⁻¹ i i|≤I₀) :
    let v := -chartB G p n V
    let L := Real.sqrt (3*(I₀+2*C^2))
    (1≤v)∧actualGraphWrittenCoordinateBound (L*v) n∧
      ∀ i : Ix3,actualGraphWrittenCoordinateBound (L*v) (e i.succ) := by
  intro v L
  have O₀ : chartB G p n n= -1 := by
    rw [←e0,O]; rfl
  have O₁ (i : Ix3) : chartB G p (e i.succ) (e i.succ)=1 := by
    rw [O]; simp [normDFrame,normFrameSign]
  obtain ⟨Hv,_,T⟩ := c30rLead14_actual_observer_tangent_components G p e O sym V V₀ (e0.symm ▸ future)
  rw [e0] at Hv
  have orthPos : ∀ w : V4,frameTwoEval (G p) V.ofLp w=0→0≤frameTwoEval (G p) w w := by
    intro w W
    let w' : SpaceTimeModel := WithLp.toLp 2 w
    change frameTwoEval (G p) V.ofLp w'.ofLp=0 at W
    change 0≤frameTwoEval (G p) w'.ofLp w'.ofLp
    rw [c30rLead14_written_frame_eval_eq_chart G p V w'] at W
    rw [c30rLead14_written_frame_eval_eq_chart]
    exact c30rLead14_true_observer_orthogonal_screen G p I F V w' V₀ W
  have W₀ : frameTwoEval (G p) V.ofLp V.ofLp= -1 :=
    (c30rLead14_written_frame_eval_eq_chart G p V V).trans V₀
  have N₀ : frameTwoEval (G p) n.ofLp n.ofLp= -1 :=
    (c30rLead14_written_frame_eval_eq_chart G p n n).trans O₀
  have Nv : frameTwoEval (G p) V.ofLp n.ofLp= -v := by
    rw [c30rLead14_written_frame_eval_eq_chart,sym V n]; dsimp only [v]; ring
  have E (i : Ix3) (d : Ix4) :
      |n d|≤L*v ∧ |e i.succ d|≤L*v := by
    have E₀ : frameTwoEval (G p) (e i.succ).ofLp (e i.succ).ofLp=1 :=
      (c30rLead14_written_frame_eval_eq_chart G p (e i.succ) (e i.succ)).trans (O₁ i)
    have E₁ : |frameTwoEval (G p) V.ofLp (e i.succ).ofLp|≤v := by
      rw [c30rLead14_written_frame_eval_eq_chart,sym V (e i.succ)]
      simpa only [e0] using T i
    exact actualGraph_observer_unit_coordinates_from_positive_price (G p) V.ofLp n.ofLp (e i.succ).ofLp
      v I₀ C Hv D S W₀ orthPos inv VC N₀ E₀ Nv E₁ d
  exact ⟨Hv,(fun d=>(E 0 d).1),(fun i d=>(E i d).2)⟩

/-- Price both actual ambient observer derivatives of a true direction
from written jets on the four original axes. -/
theorem c30rLead14_true_ambient_observer_direction_prices
    (G : Cov2) (p u : SpaceTimeModel) (V : SpaceTimeModel→SpaceTimeModel)
    (M : MetricConnectionAt G p) (Vd : DifferentiableAt ℝ V p)
    (C₀ C₁ C₂ A B L v : ℝ)
    (C₀p : 0≤C₀) (C₁p : 0≤C₁) (C₂p : 0≤C₂) (Ap : 0≤A) (Bp : 0≤B) (Lp : 0≤L) (vp : 0≤v)
    (V₀ : actualGraphWrittenCoordinateBound C₀ (V p))
    (V₁ : ∀ i,actualGraphWrittenCoordinateBound C₁ (fderiv ℝ V p (eAxis i)))
    (V₂ : ∀ i l,actualGraphWrittenCoordinateBound C₂ (fderiv ℝ (fderiv ℝ V) p (eAxis i) (eAxis l)))
    (Γ : ∀ a i l,|christoffel G p a i l|≤A)
    (Γ₁ : ∀ a i l k,|chartPartial (fun y=>christoffel G y a i l) p k|≤B)
    (U : actualGraphWrittenCoordinateBound (L*v) u) :
    let R := 8*B+32*A^2
    let B₁ := 4*L*C₁+16*A*L*C₀
    let B₂ := (16*C₂+64*B*C₀+192*A*C₁+512*A^2*C₀)*L^2
    (∀ i l,|ricci G p i l|≤R)∧
      actualGraphWrittenCoordinateBound (B₁*v) (normChartNabla G V p u)∧
      actualGraphWrittenCoordinateBound (B₂*v^2) (actualGraphAmbientObserverSecond G V p u u) := by
  intro R B₁ B₂
  refine ⟨(fun i l=>actualGraph_ricci_from_christoffel_prices G p i l A B Ap Γ Γ₁),?_,?_⟩
  · have F := actualGraph_written_linear_bound (fderiv ℝ V p) u C₁ (L*v) C₁p U V₁
    have r (a : Ix4) : |normActualOrdinaryPartial (fun y=>V y a) u p|≤4*(L*v)*C₁ := by
      rw [←actualGraph_observer_field_coordinate_differentiates V p u Vd a]
      exact F a
    intro a
    exact (actualGraph_observer_covariant_first_price G V p u Vd A C₀ (4*(L*v)*C₁) (L*v)
      Ap C₀p (by positivity) Γ V₀ U r a).trans_eq (by dsimp only [B₁]; ring)
  · intro a
    exact (actualGraph_observer_ambient_second_price G V p u u M C₀ C₁ C₂ A B (L*v) (L*v)
      C₀p C₁p C₂p Ap Bp (by positivity) (by positivity) V₀ V₁ V₂ Γ Γ₁ U U a).trans_eq
      (by dsimp only [B₂]; ring)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_true_observer_orthogonal_screen
#print axioms EMClassification.Tod4.c30rLead14_real_angle_controls_its_own_frame_coordinate_prices
#print axioms EMClassification.Tod4.c30rLead14_true_ambient_observer_direction_prices
