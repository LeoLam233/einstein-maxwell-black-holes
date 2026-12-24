import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Constructive continuous frame transport for the projections in the
original physical tangent bundle pulled back to a genuine simplex. The
parameter rectangle is compact, so one actual finite sequence of
orthogonal-projection steps is used for every parameter. This lemma
does not presume a global frame or choose one pointwise by choice. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function unitInterval
noncomputable section
set_option autoImplicit false

variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem projection_near_in_operator_norm_is_injective_on_the_old_fixed_plane
    (P Q : V→L[ℝ]V) (close : ‖Q-P‖<1) :
    Set.InjOn Q {v : V | P v=v} := by
  intro x hx y hy eq
  have hx' : P x=x := hx
  have hy' : P y=y := hy
  let w := x-y
  have pos : (Q-P) w= -w := by
    change Q (x-y)-P (x-y)= -(x-y)
    rw [map_sub,map_sub,hx',hy',eq,sub_self,zero_sub]
  have hh : ‖w‖≤‖Q-P‖*‖w‖ := by
    have h := (Q-P).le_opNorm w
    rw [pos,norm_neg] at h
    exact h
  by_contra ne
  have nw : 0<‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have lt := (mul_lt_mul_of_pos_right close nw).trans_eq (one_mul ‖w‖)
  exact (not_lt_of_ge hh) lt

theorem nearby_projection_sends_a_frame_in_its_old_actual_plane_to_an_independent_frame
    (P Q : V→L[ℝ]V) (close : ‖Q-P‖<1)
    (v : J→V) (hv : LinearIndependent ℝ v) (fix : ∀j,P (v j)=v j) :
    LinearIndependent ℝ (fun j=>Q (v j)) := by
  apply hv.map_injOn Q.toLinearMap
  have span_fix : Submodule.span ℝ (Set.range v)≤
      LinearMap.ker (P.toLinearMap-(LinearMap.id : V→ₗ[ℝ]V)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change P (v i)-v i=0
    rw [fix,sub_self]
  exact (projection_near_in_operator_norm_is_injective_on_the_old_fixed_plane P Q close).mono
    (fun x hx=>sub_eq_zero.mp (span_fix hx))

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- Actual finite-step projection transport along a uniformly written
homotopy of one family of physical planes. The terminal frame is
continuous and independent at every parameter of the same simplex. -/
theorem one_continuous_projection_homotopy_transports_one_true_frame_over_the_entire_compact_parameter
    (P : C(unitInterval × X,V→L[ℝ]V))
    (pid : ∀ x v,P x (P x v)=P x v)
    (v₀ : J→V) (independent : LinearIndependent ℝ v₀)
    (base : ∀x i,P (0,x) (v₀ i)=v₀ i) :
    ∃ v : J→C(X,V), ∀ x,LinearIndependent ℝ (fun i=>v i x) ∧
      ∀ i,P (1,x) (v i x)=v i x := by
  obtain ⟨δ,hδ,near⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous P.continuous) 1 zero_lt_one
  obtain ⟨m,dm⟩ := exists_nat_one_div_lt hδ
  let cap : ℝ := (m:ℝ)+1
  have pc : 0<cap := by dsimp [cap]; positivity
  let tag (k : ℕ) : unitInterval :=
    ⟨min ((k:ℝ)/cap) 1,le_min (div_nonneg (Nat.cast_nonneg _) pc.le) zero_le_one,min_le_right _ _⟩
  have zeroTag : tag 0=0 := Subtype.ext (by simp [tag])
  have before (k : ℕ) (hk : k≤m+1) : (tag k).val=(k:ℝ)/cap := by
    apply min_eq_left
    apply (div_le_iff₀ pc).mpr
    rw [one_mul]
    dsimp [cap]
    exact_mod_cast hk
  have lastTag : tag (m+1)=1 := by
    apply Subtype.ext
    rw [before _ le_rfl]
    change ((↑(m+1):ℝ)/cap)=1
    simp only [Nat.cast_add,Nat.cast_one]
    exact div_self pc.ne'
  have link (x : X) (k : ℕ) (hk : k+1≤m+1) :
      ‖P (tag (k+1),x)-P (tag k,x)‖<1 := by
    rw [← dist_eq_norm]
    apply near
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Subtype.dist_eq,Real.dist_eq]
    rw [before _ hk,before _ ((Nat.le_succ k).trans hk)]
    have d : (↑(k+1):ℝ)/cap-(k:ℝ)/cap=1/cap := by
      rw [Nat.cast_add,Nat.cast_one,←sub_div]
      congr 1
      ring
    rw [d,abs_of_nonneg (by positivity)]
    exact dm
  let step : ℕ→J→X→V := Nat.rec (fun i _=>v₀ i)
    (fun k prev i x=>P (tag (k+1),x) (prev i x))
  have fixed (k : ℕ) (x : X) (i : J) : P (tag k,x) (step k i x)=step k i x := by
    cases k with
    | zero =>
      change P (tag 0,x) (v₀ i)=v₀ i
      rw [zeroTag]
      exact base x i
    | succ k => exact pid _ _
  have co (k : ℕ) (i : J) : Continuous (step k i) := by
    induction k with
    | zero => exact continuous_const
    | succ k kC =>
      exact (P.continuous.comp (continuous_const.prodMk continuous_id)).clm_apply kC
  have kept (k : ℕ) (hk : k≤m+1) (x : X) : LinearIndependent ℝ (fun i=>step k i x) := by
    induction k with
    | zero => exact independent
    | succ k ih =>
      exact nearby_projection_sends_a_frame_in_its_old_actual_plane_to_an_independent_frame
        (P (tag k,x)) (P (tag (k+1),x)) (link x k hk)
        (fun i=>step k i x) (ih ((Nat.le_succ k).trans hk)) (fixed k x)
  refine ⟨fun i=>⟨step (m+1) i,co (m+1) i⟩,fun x=>⟨kept (m+1) le_rfl x,?_⟩⟩
  intro i
  simpa only [lastTag,ContinuousMap.coe_mk] using fixed (m+1) x i

#print axioms projection_near_in_operator_norm_is_injective_on_the_old_fixed_plane
#print axioms one_continuous_projection_homotopy_transports_one_true_frame_over_the_entire_compact_parameter
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
