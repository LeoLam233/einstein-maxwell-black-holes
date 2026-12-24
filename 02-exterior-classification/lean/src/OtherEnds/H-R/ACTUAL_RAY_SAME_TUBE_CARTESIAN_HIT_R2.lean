import TOD6_OTHER_END_ACTUAL_CUT_TUBE_DECODES_COORDINATES_R2
import TOD6_OTHER_END_ACTUAL_RAY_HIT_C2_TIME
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {E V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y]

theorem other_end_same_tube_height_derivative_in_its_axis
    (j : E → V) (k : V) (K : OpenPartialHomeomorph (E × ℝ) V)
    (hK : ∀ u, K u = j u.1 + u.2 • k)
    (x : E) (hx : (x,0) ∈ K.source)
    (hI : DifferentiableAt ℝ K.symm (j x)) :
    (K.symm (j x)).2 = 0 ∧ fderiv ℝ (fun p => (K.symm p).2) (j x) k = 1 := by
  have hK0 : K (x,0) = j x := by rw [hK]; simp
  have hAt : K.symm (j x) = (x,0) := by rw [←hK0,K.left_inv hx]
  refine ⟨congrArg Prod.snd hAt,?_⟩
  let g := fun t : ℝ => (x,t)
  let kline := fun t : ℝ => j x + t • k
  let ρ := fun p => (K.symm p).2
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have hE : (fun t : ℝ => t) =ᶠ[𝓝 (0:ℝ)] ρ ∘ kline := by
    filter_upwards [hg.continuousAt.eventually_mem (K.open_source.mem_nhds hx)] with t ht
    change t = (K.symm (kline t)).2
    have hKt : K (x,t) = kline t := hK (x,t)
    rw [←hKt,K.left_inv ht]
  have hD : HasDerivAt kline k 0 := by
    simpa [kline] using ((hasDerivAt_id (0:ℝ)).smul_const k).const_add (j x)
  have hρ : DifferentiableAt ℝ ρ (j x) := differentiableAt_snd.comp _ hI
  have hh : HasFDerivAt ρ (fderiv ℝ ρ (j x)) (kline 0) := by
    simpa [kline] using hρ.hasFDerivAt
  exact (hh.comp_hasDerivAt 0 hD).unique ((hasDerivAt_id (0:ℝ)).congr_of_eventuallyEq hE.symm)

theorem other_end_actual_ray_hit_decoded_in_its_same_cut_tube
    (j : E → V) (k : V) (K : OpenPartialHomeomorph (E × ℝ) V)
    (hK : ∀ u, K u = j u.1 + u.2 • k)
    (P : ℝ × Y → V) (t : ℝ) (z : Y) (x : E)
    (hx : (x,0) ∈ K.source) (hAt : P (t,z) = j x)
    (hP : ContDiffAt ℝ (1+1) P (t,z))
    (hI : ContDiffAt ℝ (1+1) K.symm (j x))
    (hk : fderiv ℝ P (t,z) (1,0) = k) :
    ∃ (τ : Y → ℝ) (X : Y → E), τ z = t ∧ X z = x ∧
      ContDiffAt ℝ (1+1) τ z ∧ ContDiffAt ℝ (1+1) X z ∧
      ∀ᶠ y in 𝓝 z, P (τ y,y) = j (X y) := by
  let ρ := fun p => (K.symm p).2
  obtain ⟨h0,h1⟩ := other_end_same_tube_height_derivative_in_its_axis j k K hK x hx
    (hI.differentiableAt (by simp))
  have hInv : ContDiffAt ℝ (1+1) K.symm (P (t,z)) := hAt ▸ hI
  have hρ : ContDiffAt ℝ (1+1) ρ (P (t,z)) := contDiffAt_snd.comp _ hInv
  obtain ⟨τ,hτ,hτC,hτZ,hτP⟩ := other_end_actual_transverse_ray_hit_has_C2_time P ρ t z hP
    hρ (hAt ▸ h0) (by rw [hk,hAt,h1]; norm_num)
  have hp0 : (fun y => P (τ y,y)) z = j x := by simpa only [hτ] using hAt
  have hI' : ContDiffAt ℝ (1+1) K.symm ((fun y => P (τ y,y)) z) := hp0 ▸ hI
  obtain ⟨X,hX,hXC,hEq⟩ := other_end_same_cut_tube_decodes_hit_coordinates
    j k K hK (fun y => P (τ y,y)) z hτP x hx hp0 hI' hτZ
  exact ⟨τ,X,hτ,hX,hτC,hXC,hEq⟩

end
end EMClassification
#print axioms EMClassification.other_end_same_tube_height_derivative_in_its_axis
#print axioms EMClassification.other_end_actual_ray_hit_decoded_in_its_same_cut_tube

