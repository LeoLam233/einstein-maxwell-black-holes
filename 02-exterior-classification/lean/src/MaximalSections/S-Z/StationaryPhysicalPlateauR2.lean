import C30RTod5PhysicalCollarOverlapR2

namespace EMClassification.Tod4
open Set Function Filter Topology ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The stationary written tensor after adding the genuine angular
velocity of the old clock. The radius here is the physical one,
so the plateau changes only A and R, never the differential dr. -/
def c30rTod5StationaryPhysicalCappedTube
    (a r : ℝ) (γ : E→L[ℝ]E→L[ℝ]ℝ) (Z : E)
    (u v : ℝ×ℝ×E) : ℝ :=
  -(a*u.1*v.1)+r*u.2.1*v.2.1+γ (u.2.2+u.1 • Z) (v.2.2+v.1 • Z)

set_option maxHeartbeats 0 in
/-- The one exact stationary clock change on the physical model
keeps the angular observer term in the full tensor. The strict
time direction is the normal to the original time levels, not
the stationary column when it happens to be spacelike. This
calculation covers both inner types and the outer flat cap. -/
theorem c30rTod5_the_true_stationary_angle_change_reads_the_capped_tensor_and_its_own_temporal_normal
    (J : E≃L[ℝ]E') (a r ρ : ℝ) (a₀ : 0<a) (r₀ : 0<r)
    (γ : E→L[ℝ]E→L[ℝ]ℝ) (γ' : E'→L[ℝ]E'→L[ℝ]ℝ)
    (angle : ∀ u v,γ' (J u) (J v)=γ u v)
    (Y W : E) (W' : E') (trans : J W=W')
    (gp : ∀ e : E,e≠0→0<γ e e) :
    let Z := Y+ρ • W
    let F := fun u : ℝ×ℝ×E=>(u.1,u.2.1,J (u.2.2+u.1 • Y))
    let g := c30rTod5StationaryPhysicalCappedTube a r γ Z
    (∀ u v,c30rTod5StationaryPhysicalCappedTube a r γ' (ρ • W') (F u) (F v)=g u v) ∧
    let n : ℝ×ℝ×E := ((Real.sqrt a)⁻¹,0,-((Real.sqrt a)⁻¹ • Z))
    let θ : ℝ×ℝ×E := (-a⁻¹,0,a⁻¹ • Z)
    0<n.1 ∧ g n n= -1 ∧ (∀ u,g θ u=u.1) ∧
      g θ θ= -a⁻¹ ∧ (∀ u,u.1=0→u≠0→0<g u u) ∧
      (∀ u v,g (u.1,-u.2.1,u.2.2) (v.1,-v.2.1,v.2.2)=g u v) := by
  intro Z F g
  have A (u : ℝ×ℝ×E) :
      J (u.2.2+u.1 • Y)+u.1 • (ρ • W')=J (u.2.2+u.1 • Z) := by
    simp only [Z,smul_add,map_add,map_smul,trans]
    abel
  refine ⟨?_,?_⟩
  · intro u v
    change -(a*u.1*v.1)+r*u.2.1*v.2.1+
      γ' (J (u.2.2+u.1 • Y)+u.1 • (ρ • W')) (J (v.2.2+v.1 • Y)+v.1 • (ρ • W'))=
      -(a*u.1*v.1)+r*u.2.1*v.2.1+γ (u.2.2+u.1 • Z) (v.2.2+v.1 • Z)
    rw [A u,A v,angle]
  · intro n θ
    have s := Real.sqrt_pos.mpr a₀
    have m (u : ℝ×ℝ×E) : g θ u=u.1 := by
      dsimp only [g,c30rTod5StationaryPhysicalCappedTube,θ,Prod.fst,Prod.snd]
      simp only [neg_smul,add_neg_cancel,map_zero,ContinuousLinearMap.zero_apply,zero_mul,mul_zero,add_zero]
      field_simp
    refine ⟨inv_pos.mpr s,?_,m,m θ,?_,?_⟩
    · dsimp only [g,c30rTod5StationaryPhysicalCappedTube,n,Prod.fst,Prod.snd]
      simp only [neg_add_cancel,map_zero,ContinuousLinearMap.zero_apply,zero_mul,mul_zero,add_zero]
      have E : a=Real.sqrt a*Real.sqrt a := by nlinarith only [Real.sq_sqrt a₀.le]
      have z : a*(Real.sqrt a)⁻¹*(Real.sqrt a)⁻¹=1 := by
        calc
          _=(Real.sqrt a*Real.sqrt a)*(Real.sqrt a)⁻¹*(Real.sqrt a)⁻¹ :=
            congrArg (fun b : ℝ=>b*(Real.sqrt a)⁻¹*(Real.sqrt a)⁻¹) E
          _=1 := by field_simp
      rw [z]
    · rintro ⟨t,x,y⟩ ht h
      change t=0 at ht
      subst t
      change 0< -(a*0*0)+r*x*x+γ (y+0 • Z) (y+0 • Z)
      simp only [mul_zero,neg_zero,zero_add,zero_smul,add_zero]
      by_cases k : x=0
      · subst x
        have Y : y≠0 := fun H=>h (by simp [H])
        simpa only [mul_zero,zero_add] using gp y Y
      · have K : 0<r*x*x := by
          rw [mul_assoc]
          exact mul_pos r₀ (mul_self_pos.mpr k)
        have Y : 0≤γ y y := by
          by_cases h : y=0
          · simp [h]
          · exact (gp y h).le
        exact add_pos_of_pos_of_nonneg K Y
    · intro u v
      change -(a*u.1*v.1)+r*(-u.2.1)*(-v.2.1)+γ (u.2.2+u.1 • Z) (v.2.2+v.1 • Z)=
        -(a*u.1*v.1)+r*u.2.1*v.2.1+γ (u.2.2+u.1 • Z) (v.2.2+v.1 • Z)
      ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_stationary_angle_change_reads_the_capped_tensor_and_its_own_temporal_normal
