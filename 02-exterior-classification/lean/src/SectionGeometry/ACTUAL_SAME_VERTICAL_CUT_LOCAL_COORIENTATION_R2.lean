import TOD4_S1_ACTUAL_ORIGINAL_SIDE_COORIENTATION_FROM_VERTICAL
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The sign of a second defining function is recovered in the
first genuine transverse room. A derivative at the common cut
point, not a separately assumed rectangular comparison, pays
the two local side signs throughout a smaller room. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology ContDiff
noncomputable section

theorem actualS1_same_vertical_defining_function_has_exact_local_signs
    (f : ℝ×SpaceModel→ℝ) (y₀ : SpaceModel)
    (C : ContDiffAt ℝ 1 f (0,y₀))
    (T : 0<fderiv ℝ f (0,y₀) ((1:ℝ),0))
    (Z : ∀ᶠ y in 𝓝 y₀,f (0,y)=0) :
    ∀ᶠ p in 𝓝 ((0:ℝ),y₀),
      ((0<f p↔0<p.1) ∧ (f p<0↔p.1<0)) := by
  obtain ⟨D,S,Sn,DC,DF⟩ := contDiffAt_one_iff.mp C
  have pS : ((0:ℝ),y₀)∈S := mem_of_mem_nhds Sn
  have TE : 0<D (0,y₀) ((1:ℝ),0) := by rw [←(DF _ pS).fderiv]; exact T
  have CT : ContinuousAt (fun p=>D p ((1:ℝ),0)) (0,y₀) :=
    (DC.continuousAt Sn).clm_apply continuousAt_const
  have Q : {p | p∈S ∧ 0<D p ((1:ℝ),0)}∈𝓝 ((0:ℝ),y₀) :=
    inter_mem Sn (CT.tendsto (Ioi_mem_nhds TE))
  obtain ⟨δ,d0,In⟩ := Metric.mem_nhds_iff.mp Q
  have W (s : ℝ) (y : SpaceModel) (S' : s∈Icc (-δ/2) (δ/2)) (Y : y∈ball y₀ (δ/2)) :
      (s,y)∈S ∧ 0<D (s,y) ((1:ℝ),0) := by
    apply In
    change dist (s,y) ((0:ℝ),y₀)<δ
    rw [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
    have NE : -(δ/2)≤s := by linarith only [S'.1]
    exact ⟨(abs_le.mpr ⟨NE,S'.2⟩).trans_lt (half_lt_self d0),Y.trans (half_lt_self d0)⟩
  have Nd : Ioo (-δ/2) (δ/2)×ˢball y₀ (δ/2)∈𝓝 ((0:ℝ),y₀) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith only [d0]) (half_pos d0))
      (ball_mem_nhds _ (half_pos d0))
  have sy : Tendsto (fun p : ℝ×SpaceModel=>p.2) (𝓝 ((0:ℝ),y₀)) (𝓝 y₀) :=
    continuous_snd.continuousAt.tendsto
  have NZ : ∀ᶠ p in 𝓝 ((0:ℝ),y₀),f (0,p.2)=0 := sy.eventually Z
  filter_upwards [Nd,NZ] with p P Zp
  let g := fun s : ℝ=>f (s,p.2)
  have gD (s : ℝ) (J : s∈Icc (-δ/2) (δ/2)) :
      HasDerivAt g (D (s,p.2) ((1:ℝ),0)) s := by
    have A : HasDerivAt (fun r : ℝ=>(r,p.2)) ((1:ℝ),(0:SpaceModel)) s := by
      simpa only [id_eq] using (hasDerivAt_id s).prodMk (hasDerivAt_const s p.2)
    exact (DF _ (W s p.2 J P.2).1).comp_hasDerivAt s A
  have gC : ContinuousOn g (Icc (-δ/2) (δ/2)) :=
    fun s S'=> (gD s S').continuousAt.continuousWithinAt
  have Mono := strictMonoOn_of_deriv_pos (convex_Icc (-δ/2) (δ/2)) gC (fun s S'=>by
    have J : s∈Icc (-δ/2) (δ/2) := interior_subset S'
    rw [(gD s J).deriv]
    exact (W s p.2 J P.2).2)
  have z0 : (0:ℝ)∈Icc (-δ/2) (δ/2) := ⟨by linarith only [d0],(half_pos d0).le⟩
  have zp : p.1∈Icc (-δ/2) (δ/2) := ⟨P.1.1.le,P.1.2.le⟩
  have zG : g 0=0 := Zp
  exact ⟨by simpa only [zG,g,Prod.eta] using Mono.lt_iff_lt z0 zp,
    by simpa only [zG,g,Prod.eta] using Mono.lt_iff_lt zp z0⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_vertical_defining_function_has_exact_local_signs