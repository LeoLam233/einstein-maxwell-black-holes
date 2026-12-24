import C30RTod6TheInstalledSharpBandItselfAndItsFixedRimBoundGiveEveryMaterialPointOfARealRetainedDepthAnnulusItsUniqueSmoothCorotatingMaximalGraph
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric TopologicalSpace ContinuousLinearMap
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "Ω" => (ℝ × ℝ)
local notation "I₂" => 𝓘(ℝ, Ω)

/-- The fixed positive spatial window and the actual angular chart determine a single upper scale before the cutoff is chosen. For each such scale, every sufficiently late physical cutoff contains the whole window in an open slightly larger genuine angular room. The depth and angle used by the physical graph are exactly those of the material zoom. -/
theorem c30rTod6_on_each_actual_buffered_positive_rindler_window_one_may_fix_the_physical_scale_first_then_take_all_late_cuts_and_read_the_whole_window_in_the_same_original_angular_chart
 {C : Type*} [TopologicalSpace C] [ChartedSpace Ω C] [IsManifold I₂ ∞ C]
 (θ : OpenPartialHomeomorph C Ω) (inv : ContMDiffOn I₂ I₂ ∞ θ.symm θ.target)
 (y : Ω) (yt : y ∈ θ.target) (K : Set V) (kc : IsCompact K) (ne : K.Nonempty)
 (pos : ∀ x ∈ K, 0 < x 0) (low : ℝ) (cuts : ℕ → ℝ) (late : Tendsto cuts atTop atTop) :
 ∃ ε₀ > 0, ∀ ε ∈ Ioc (0:ℝ) ε₀, ∃ N : ℕ, ∀ n ≥ N, ∃ U : Opens V, K ⊆ U ∧
  ∀ x ∈ U, (0 < x 0 ∧ low < -Real.log (ε*x 0) ∧ -Real.log (ε*x 0) < cuts n ∧
     y + ε • (x 1,x 2) ∈ θ.target) ∧
    ContDiffAt ℝ ∞ (fun v:V => -Real.log (ε*v 0)) x ∧
    ContMDiffAt 𝓘(ℝ,V) I₂ ∞ (fun v:V => θ.symm (y+ε • (v 1,v 2))) x := by
 classical
 let read (i:Ix3) : V →L[ℝ] ℝ := EuclideanSpace.proj i
 let f : V×ℝ → ℝ×Ω := fun q => (q.2*(q.1 0), y+ q.2 • (q.1 1,q.1 2))
 have rc (i:Ix3) : Continuous (fun q:V×ℝ => q.1 i) := (read i).continuous.comp continuous_fst
 have fc : Continuous f := (continuous_snd.mul (rc 0)).prodMk
    (continuous_const.add (continuous_snd.smul ((rc 1).prodMk (rc 2))))
 let Z := f ⁻¹' (Iio (Real.exp (-low)) ×ˢ θ.target)
 have oz : IsOpen Z := (isOpen_Iio.prod θ.open_target).preimage fc
 have on0 : K ×ˢ ({0}:Set ℝ) ⊆ Z := by
   rintro ⟨x,t⟩ ⟨_,ht⟩
   have tz : t=0 := Set.mem_singleton_iff.mp ht
   change t*x 0 < Real.exp (-low) ∧ y+t • (x 1,x 2) ∈ θ.target
   rw [tz,zero_mul,zero_smul,add_zero]
   exact ⟨Real.exp_pos _,yt⟩
 obtain ⟨T,D,_,od,ck,pt,tube⟩ := generalized_tube_lemma kc
   (show IsCompact ({0}:Set ℝ) from isCompact_singleton) oz on0
 obtain ⟨r,rp,br⟩ := Metric.mem_nhds_iff.mp (od.mem_nhds (pt (Set.mem_singleton 0)))
 refine ⟨r/2,half_pos rp,?_⟩
 intro ε he
 have ed : ε∈D := br (show ε∈ball (0:ℝ) r by
   rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he.1];exact he.2.trans_lt (half_lt_self rp))
 obtain ⟨p,pk,le0⟩ := kc.exists_isMinOn (f:=fun x:V => x 0) ne (read 0).continuous.continuousOn
 have pr : 0 < ε*p 0 := mul_pos he.1 (pos p pk)
 obtain ⟨N,hn⟩ := eventually_atTop.1 (late.eventually_ge_atTop (-Real.log (ε*p 0)+1))
 refine ⟨N,?_⟩
 intro n nn
 have pn : -cuts n < Real.log (ε*p 0) := by have := hn n nn; linarith
 have emin : Real.exp (-cuts n) < ε*p 0 := (Real.lt_log_iff_exp_lt pr).mp pn
 let pR:V→ℝ := fun x => ε*x 0
 let pA:V→Ω := fun x => y+ε • (x 1,x 2)
 have rs : ContDiff ℝ ∞ pR := contDiff_const.mul (read 0).contDiff
 have apair : ContDiff ℝ ∞ (fun v:V => (v 1,v 2)) := (read 1).contDiff.prodMk (read 2).contDiff
 have angularScale : ContDiff ℝ ∞ (fun v:V => ε • (v 1,v 2)) := apair.const_smul ε
 have ang : ContDiff ℝ ∞ pA := (contDiff_const (c:=y)).add angularScale
 let U : Opens V := ⟨pR ⁻¹' Ioo (Real.exp (-cuts n)) (Real.exp (-low)) ∩ pA ⁻¹' θ.target,
     (isOpen_Ioo.preimage rs.continuous).inter (θ.open_target.preimage ang.continuous)⟩
 refine ⟨U,?_,?_⟩
 · intro x hx
   have hv := tube (show (x,ε)∈T×ˢD from ⟨ck hx,ed⟩)
   change pR x < Real.exp (-low) ∧ pA x ∈ θ.target at hv
   exact ⟨⟨emin.trans_le (mul_le_mul_of_nonneg_left (le0 hx) he.1.le),hv.1⟩,hv.2⟩
 · intro x hx
   change (Real.exp (-cuts n)<pR x ∧ pR x<Real.exp (-low)) ∧ pA x∈θ.target at hx
   have v : 0<ε*x 0 := (Real.exp_pos _).trans hx.1.1
   have hL := (Real.log_lt_iff_lt_exp v).mpr hx.1.2
   have hU := (Real.lt_log_iff_exp_lt v).mpr hx.1.1
   have xx : 0<x 0 := pos_of_mul_pos_right v he.1.le
   refine ⟨⟨xx,by linarith,by linarith,hx.2⟩,?_,?_⟩
   · exact ((Real.contDiffAt_log.mpr v.ne').comp x rs.contDiffAt).neg
   · exact (inv.contMDiffAt (θ.open_target.mem_nhds hx.2)).comp x
        (contMDiffAt_iff_contDiffAt.mpr ang.contDiffAt)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_on_each_actual_buffered_positive_rindler_window_one_may_fix_the_physical_scale_first_then_take_all_late_cuts_and_read_the_whole_window_in_the_same_original_angular_chart
