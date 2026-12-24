import integration_tod3.RecoveryActualRayImproperLimit
import integration_tod3.RecoveryActualOuterChordEstimate

/-! The limit in C30R L5270–5274 uses the radial speed of the very
same development and the true transverse paths at fixed cylinder
height. One radial ray suffices; the common limit is uniform. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section

theorem actual_recovery_exp_ray_tail
    (f d : ℝ→SpaceModel) (s₀ C σ : ℝ) (_C0 : 0≤C) (σ0 : 0<σ)
    (dc : ContinuousOn d (Ici s₀)) (df : ∀ s≥s₀,HasDerivAt f (d s) s)
    (radial : ∀ s≥s₀,‖d s‖≤C*Real.exp ((-σ)*s)) :
    ∃ a,Tendsto f atTop (𝓝 a) ∧ ∀ s≥s₀,‖f s-a‖≤(C/σ)*Real.exp ((-σ)*s) := by
  have H (s : ℝ) : IntegrableOn (fun t : ℝ=>C*Real.exp ((-σ)*t)) (Ioi s) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos σ0) s).const_mul C
  have I : IntegrableOn d (Ioi s₀) := (H s₀).mono'
    ((dc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun s hs=>radial s hs.le))
  obtain ⟨a,ha,h⟩ := actual_recovery_ray_limit_integrable f d s₀ dc df I
  refine ⟨a,ha,?_⟩
  intro s hs
  refine (h s hs).trans ?_
  have Q : (∫ t in Ioi s,‖d t‖)≤∫ t in Ioi s,C*Real.exp ((-σ)*t) :=
    setIntegral_mono_on ((I.mono_set (Ioi_subset_Ioi hs)).norm) (H s) measurableSet_Ioi
      (fun t ht=>radial t (hs.trans (show s<t from ht).le))
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos σ0)] at Q
  refine Q.trans_eq ?_
  field_simp

theorem actual_recovery_exp_paths_transverse
    {M Ω : Type*} (Y : M→SpaceModel) (endRead : ℝ→Ω→M)
    (s : ℝ) (L : ℝ) (v w : Ω)
    (g : ℝ→M) (d : ℝ→SpaceModel)
    (first : g 0=endRead s v) (last : g 1=endRead s w)
    (hd : ∀ t∈Icc (0:ℝ) 1,HasDerivAt (Y ∘ g) (d t) t)
    (speed : ∀ t∈Icc (0:ℝ) 1,‖d t‖≤L) :
    ‖Y (endRead s w)-Y (endRead s v)‖≤L := by
  have Q := norm_image_sub_le_of_norm_deriv_le_segment_01' (f:=Y ∘ g)
    (fun t ht=>(hd t ht).hasDerivWithinAt)
    (fun t ht=>speed t ⟨ht.1,ht.2.le⟩)
  simpa only [Function.comp_apply,first,last] using Q

theorem actual_recovery_same_inner_end_uniform_point
    {M Ω : Type*} (Y : M→SpaceModel) (read : ℝ→Ω→M) (v₀ : Ω)
    (d : ℝ→SpaceModel) (s₀ C K σ : ℝ) (C0 : 0≤C) (_K0 : 0≤K) (σ0 : 0<σ)
    (dc : ContinuousOn d (Ici s₀)) (df : ∀ s≥s₀,HasDerivAt (fun t=>Y (read t v₀)) (d s) s)
    (radial : ∀ s≥s₀,‖d s‖≤C*Real.exp ((-σ)*s))
    (transverse : ∀ s≥s₀,∀ v,‖Y (read s v)-Y (read s v₀)‖≤K*Real.exp ((-σ)*s)) :
    ∃ a,
      (∀ s≥s₀,∀ v,‖Y (read s v)-a‖≤(K+C/σ)*Real.exp ((-σ)*s)) ∧
      (∀ V : Set SpaceModel,V∈𝓝 a→∃ S≥s₀,∀ s≥S,∀ v,Y (read s v)∈V) := by
  obtain ⟨a,_,hr⟩ := actual_recovery_exp_ray_tail (fun t=>Y (read t v₀)) d s₀ C σ C0 σ0 dc df radial
  have U (s : ℝ) (hs : s₀≤s) (v : Ω) :
      ‖Y (read s v)-a‖≤(K+C/σ)*Real.exp ((-σ)*s) := by
    calc
      _≤‖Y (read s v)-Y (read s v₀)‖+‖Y (read s v₀)-a‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _≤K*Real.exp ((-σ)*s)+(C/σ)*Real.exp ((-σ)*s) :=
        add_le_add (transverse s hs v) (hr s hs)
      _=_ := (add_mul _ _ _).symm
  refine ⟨a,U,?_⟩
  intro V hv
  obtain ⟨ε,ε0,hε⟩ := Metric.mem_nhds_iff.mp hv
  have H : Tendsto (fun s : ℝ=>(K+C/σ)*Real.exp ((-σ)*s)) atTop (𝓝 (0:ℝ)) := by
    have T : Tendsto (fun s : ℝ=>σ*s) atTop atTop := tendsto_id.const_mul_atTop σ0
    have E := (Real.tendsto_exp_neg_atTop_nhds_zero.comp T).const_mul (K+C/σ)
    simpa only [Function.comp_apply,neg_mul,mul_zero] using E
  have evt : ∀ᶠ s : ℝ in atTop,(K+C/σ)*Real.exp ((-σ)*s)<ε :=
    H (Iio_mem_nhds ε0)
  obtain ⟨s,hs⟩ := eventually_atTop.1 evt
  refine ⟨max s₀ s,le_max_left _ _,fun t ht v=>hε ?_⟩
  rw [mem_ball,dist_eq_norm]
  exact (U t ((le_max_left s₀ s).trans ht) v).trans_lt (hs t ((le_max_right s₀ s).trans ht))

#print axioms actual_recovery_exp_ray_tail
#print axioms actual_recovery_exp_paths_transverse
#print axioms actual_recovery_same_inner_end_uniform_point
end
end EMClassification.Tod3.Recovery
