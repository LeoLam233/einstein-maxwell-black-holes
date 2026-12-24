import TOD4_DEGENERATE_END_ACTUAL_NH_NORMALIZED_PULLBACK_R3

open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In scaled coordinates (z,y,θ), the angular label used by
the degenerate graph is the very same flow Φ(y*z,θ). -/
def actualGraphDegenerateCorotatingAngularPhase (Φ : ℝ×E→E)
    (p : actualNHSpacetimePhase E) : actualNHSpacetimePhase E :=
  (p.1,p.2.1,Φ (p.2.1*p.1,p.2.2))

theorem actualGraph_degenerate_native_angular_phase_has_its_true_joint_derivative
    (Φ : ℝ×E→E) (p : actualNHSpacetimePhase E)
    (D : ℝ×E→L[ℝ]E) (J : HasFDerivAt Φ D (p.2.1*p.1,p.2.2))
    (C : E→L[ℝ]E) (W' : E)
    (time : D (1,0)=W') (ang : ∀ w,D (0,w)=C w) (u : actualNHSpacetimePhase E) :
    fderiv ℝ (actualGraphDegenerateCorotatingAngularPhase Φ) p u=
      (u.1,u.2.1,C u.2.2+(p.1*u.2.1+p.2.1*u.1) • W') := by
  let P := ContinuousLinearMap.fst ℝ ℝ (ℝ×E)
  let Q := (ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×E))
  let Z := (ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×E))
  let A := (p.1 • Q+p.2.1 • P).prod Z
  have B : HasFDerivAt (fun x : actualNHSpacetimePhase E=>(x.2.1*x.1,x.2.2)) A p := by
    have C := ((Q.hasFDerivAt (x:=p)).mul (P.hasFDerivAt (x:=p))).prodMk (Z.hasFDerivAt (x:=p))
    change HasFDerivAt (fun x : actualNHSpacetimePhase E=>(x.2.1*x.1,x.2.2))
      ((p.2.1 • P+p.1 • Q).prod Z) p at C
    change HasFDerivAt (fun x : actualNHSpacetimePhase E=>(x.2.1*x.1,x.2.2))
      ((p.1 • Q+p.2.1 • P).prod Z) p
    rw [add_comm (p.1 • Q) (p.2.1 • P)]
    exact C
  have H : HasFDerivAt (actualGraphDegenerateCorotatingAngularPhase Φ)
      (P.prod (Q.prod (D.comp A))) p :=
    P.hasFDerivAt.prodMk (Q.hasFDerivAt.prodMk (J.comp p B))
  rw [H.fderiv]
  have decomp (t : ℝ) (v : E) : D (t,v)=C v+t • W' := by
    rw [show (t,v)=t • ((1,0):ℝ×E)+(0,v) by apply Prod.ext <;> simp,
      map_add,map_smul,time,ang,add_comm]
  change (u.1,u.2.1,D (p.1*u.2.1+p.2.1*u.1,u.2.2))=_
  rw [decomp]

/-- The time-angular connection of the already normalized
degenerate physical model is exactly the radial-angular
connection in the scaled graph labels. No angular direction is
divided by its size, so this change also works at the fixed axis. -/
theorem actualGraph_degenerate_angular_flow_moves_same_time_shift_to_radial_shift_and_keeps_vertical
    (Φ : ℝ×E→E) (p : actualNHSpacetimePhase E) (Γ : ℝ)
    (D : ℝ×E→L[ℝ]E) (A : HasFDerivAt Φ D (p.2.1*p.1,p.2.2))
    (C : E→L[ℝ]E) (W W' : E) (push : C W=W')
    (time : D (1,0)=W') (ang : ∀ w,D (0,w)=C w)
    (γ η : E→L[ℝ]E→L[ℝ]ℝ) (isom : ∀ u v,η (C u) (C v)=γ u v) :
    let T := fderiv ℝ (actualGraphDegenerateCorotatingAngularPhase Φ) p
    (∀ u v : actualNHSpacetimePhase E,
      actualNHDegenerateStaticTimeModel γ Γ p.2.1 W u v=
        Γ*(-p.2.1^2*u.1*v.1+u.2.1*v.2.1/p.2.1^2)+
          η ((T u).2.2-(p.1*u.2.1) • W') ((T v).2.2-(p.1*v.2.1) • W')) ∧
    T (1,0,-p.2.1 • W)=(1,0,0) ∧
    actualNHDegenerateStaticTimeModel γ Γ p.2.1 W (1,0,-p.2.1 • W) (1,0,-p.2.1 • W)=
      -Γ*p.2.1^2 := by
  intro T
  have E (u : actualNHSpacetimePhase E) :
      (T u).2.2-(p.1*u.2.1) • W'=C (u.2.2+(p.2.1*u.1) • W) := by
    change (fderiv ℝ (actualGraphDegenerateCorotatingAngularPhase Φ) p u).2.2-_=_
    rw [actualGraph_degenerate_native_angular_phase_has_its_true_joint_derivative Φ p D A C W' time ang,
      map_add,map_smul,push,add_smul]
    change C u.2.2+((p.1*u.2.1) • W'+(p.2.1*u.1) • W')-(p.1*u.2.1) • W'=
      C u.2.2+(p.2.1*u.1) • W'
    abel
  refine ⟨?_,?_,?_⟩
  · intro u v
    rw [E,E,isom]
    rfl
  · change fderiv ℝ (actualGraphDegenerateCorotatingAngularPhase Φ) p (1,0,-p.2.1 • W)=_
    rw [actualGraph_degenerate_native_angular_phase_has_its_true_joint_derivative Φ p D A C W' time ang]
    simp [push,neg_smul]
  · unfold actualNHDegenerateStaticTimeModel
    simp [neg_smul]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_degenerate_native_angular_phase_has_its_true_joint_derivative
#print axioms EMClassification.Tod4.actualGraph_degenerate_angular_flow_moves_same_time_shift_to_radial_shift_and_keeps_vertical
