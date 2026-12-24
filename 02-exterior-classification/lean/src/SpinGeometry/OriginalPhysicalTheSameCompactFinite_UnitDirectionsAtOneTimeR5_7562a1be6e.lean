import C30RSeatSpin.OriginalPhysicalTheSameFiniteAngularPointWriterHasItsContinuousTrueTimeDerivativeInEveryRealReceivingRoomR2
import Mathlib.Analysis.Calculus.MeanValue

/-! Nonzero true first velocity at zero becomes strict opposite
separation at one common physical time on the actual compact direction
family. The mean-value estimate is in a single genuine receiving room
for the two marks and for the whole intervening segment. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter Metric Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false

namespace ActualNativeSupportedAngularMove
variable {X Z E J : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {b : C(Z,X)}
local notation "Move" => ActualNativeSupportedAngularMove (E:=E) b

theorem the_same_actual_angular_writer_separates_both_true_directions_at_any_one_sufficiently_small_positive_time_on_the_whole_compact_family
    [CompactSpace Z] (P : J → Move) (L : List J)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ ((P j).room ∘ (P i).room.symm)
      ((P i).room.target ∩ (P i).room.symm ⁻¹' (P j).room.source))
    (live : ∀z,∃ (j : J) (v : E), b z∈(P j).room.source ∧ v≠(0:E) ∧
      HasDerivAt (fun t : ℝ=>(P j).room (actualFiniteOriginalAngularPointWriter (L.map P) (t,z))) v 0) :
    ∃δ : ℝ,0<δ ∧ ∀z t,0<t→t<δ→
      actualFiniteOriginalAngularPointWriter (L.map P) (t,z) ≠
        actualFiniteOriginalAngularPointWriter (L.map P) (-t,z) := by
  classical
  let F := actualFiniteOriginalAngularPointWriter (L.map P)
  let O (j : J) := trueNativeAngularReceivingDomain (L.map P) (P j).room
  have Oo (j : J) : IsOpen (O j) := trueNativeAngularReceivingDomain_isOpen _ _
  choose V Vc Vd using
    the_finite_writer_of_the_same_original_local_moves_has_a_joint_continuous_physical_time_derivative_in_every_original_receiving_room P smooth L
  obtain ⟨_,_,d₀,f₀⟩ := the_same_finite_original_angular_moves_have_one_open_continuous_domain_around_the_entire_zero_section (L.map P)
  have localNear (z : Z) :
      ∃ j : J,∃ d : ℝ,∃ U : Set Z,
        0<d ∧ IsOpen U ∧ z∈U ∧ 0 < ‖V j (0,z)‖ ∧
        ∀ t x,|t|<d→x∈U→(t,x)∈O j ∧ ‖V j (t,x)-V j (0,z)‖ < ‖V j (0,z)‖/2 := by
    obtain ⟨j,v,bz,ne,Vz⟩ := live z
    have inO : (0,z)∈O j := by
      refine ⟨d₀ z,?_⟩
      change actualFiniteOriginalAngularPointWriter (L.map P) (0,z) ∈ (P j).room.source
      rw [f₀]
      exact bz
    have same := (Vd j (0,z) inO).unique Vz
    have vp : 0 < ‖V j (0,z)‖ := by rw [same]; exact norm_pos_iff.mpr ne
    let R := O j ∩ (V j) ⁻¹' (Metric.ball (V j (0,z)) (‖V j (0,z)‖/2))
    have Ro : IsOpen R := (Vc j).isOpen_inter_preimage (Oo j) Metric.isOpen_ball
    have w : (0,z)∈R := ⟨inO,Metric.mem_ball_self (half_pos vp)⟩
    obtain ⟨W,U,wo,uo,w0,zu,inc⟩ := isOpen_prod_iff.mp Ro 0 z w
    obtain ⟨d,dp,bw⟩ := Metric.isOpen_iff.mp wo 0 w0
    refine ⟨j,d,U,dp,uo,zu,vp,?_⟩
    intro t x ht hx
    have bT : t ∈ Metric.ball (0:ℝ) d := by
      rwa [Metric.mem_ball,Real.dist_eq,sub_zero]
    have r := inc (show (t,x)∈W×ˢU from ⟨bw bT,hx⟩)
    exact ⟨r.1,by simpa only [mem_preimage,Metric.mem_ball,dist_eq_norm] using r.2⟩
  choose j d U dp uo zu v0 own using localNear
  let W := ⋃ z : Z, Metric.ball (0:ℝ) (d z) ×ˢ U z
  have Wo : IsOpen W := isOpen_iUnion (fun z=>Metric.isOpen_ball.prod (uo z))
  have inW : ({0}:Set ℝ)×ˢ(univ:Set Z)⊆W := by
    rintro ⟨t,z⟩ ⟨ht,_⟩
    have eq : t=0 := mem_singleton_iff.mp ht
    subst t
    exact mem_iUnion.mpr ⟨z,Metric.mem_ball_self (dp z),zu z⟩
  obtain ⟨T,B,To,_,T0,Ball,Tube⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({0}:Set ℝ)) (isCompact_univ : IsCompact (univ:Set Z)) Wo inW
  obtain ⟨δ,δp,into⟩ := Metric.isOpen_iff.mp To 0 (T0 (mem_singleton _))
  refine ⟨δ,δp,?_⟩
  intro z t t0 small equals
  have it : t ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos t0]
    exact small
  have reach : (t,z)∈W := Tube (show (t,z)∈T×ˢB from ⟨into it,Ball (mem_univ z)⟩)
  obtain ⟨z₀,r⟩ := mem_iUnion.mp reach
  have td : t < d z₀ := by
    have e : t ∈ Metric.ball (0:ℝ) (d z₀) := r.1
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos t0] at e
  let a := V (j z₀) (0,z₀)
  let H (s : ℝ) := (P (j z₀)).room (F (s,z)) - s • a
  have near (s : ℝ) (hs : s∈Icc (-t) t) :
      (s,z)∈O (j z₀) ∧ ‖V (j z₀) (s,z)-a‖ < ‖a‖/2 :=
    own z₀ s z ((abs_le.mpr ⟨hs.1,hs.2⟩).trans_lt td) r.2
  have dH (s : ℝ) (hs : s∈Icc (-t) t) :
      HasDerivWithinAt H (V (j z₀) (s,z)-a) (Icc (-t) t) s :=
    ((Vd (j z₀) (s,z) (near s hs).1).sub (by
      simpa only [id_eq,one_smul] using (hasDerivAt_id s).smul_const a)).hasDerivWithinAt
  have hT : t∈Icc (-t) t := ⟨by linarith,le_rfl⟩
  have estimate := norm_image_sub_le_of_norm_deriv_le_segment' (f:=H) (C:=‖a‖/2) dH
    (fun s hs=>(near s (Ico_subset_Icc_self hs)).2.le) t hT
  have normH : ‖H t-H (-t)‖=(t- -t)*‖a‖ := by
    have eq : H t-H (-t)= -((t- -t)•a) := by
      unfold H
      have ef : F (t,z)=F (-t,z) := equals
      rw [ef,sub_smul,neg_sub]
      abel
    rw [eq,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<t- -t)]
  rw [normH] at estimate
  have positive : 0 < ‖a‖*(t- -t) := mul_pos (v0 z₀) (by linarith)
  nlinarith

#print axioms the_same_actual_angular_writer_separates_both_true_directions_at_any_one_sufficiently_small_positive_time_on_the_whole_compact_family
end ActualNativeSupportedAngularMove
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
