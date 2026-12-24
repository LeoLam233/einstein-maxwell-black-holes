import C30RTod5OneFixedActualSharpComparisonGraphPaysTheEntireCompactTiltReserveR2
import C30RSeatEndsTheCompactGenuineNormalBlowupHasUniformFirstJetErrorFromItsActualSignedValueAndFirstDerivativeOnTheUnmovedAngularFootR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "E₀" => (ℝ×E)

/-- An original smooth physical shrink family needs no supplied
uniform lapse or derivative reserve for the varying graph. Its
single limit-time observer is timelike on the reference board;
compactness gives one true scaled pressure and all the chart
derivatives required by the weighted graph angle estimate. -/
theorem c30rTod5_each_actual_native_shrink_family_with_a_temporal_reference_clock_pays_one_uniform_whole_scaled_ambient_angle_reserve
    (G:ℝ→Cov2)(σ:E→ℝ)(O:Set E₀)(Oo:IsOpen O)
    (K:Set E)(Kc:IsCompact K)
    (kO:∀p∈K,(0,p)∈O)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun q:E₀=>G q.1 q.2 i j) O)
    (σs:ContDiffOn ℝ ∞ (fun q:E₀=>σ q.2) O)
    (det₀:∀p∈K,(G 0 p).det≠0)
    (plus:∀p∈K,0<graphActualClockSquare (G 0) σ p):
    ∃ε₀>0,∃a b C L:ℝ,0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
      ∀e∈Icc (0:ℝ) ε₀,∀p∈K,(e,p)∈O ∧ IsUnit (G e p).det ∧
        C30RLead14OriginalWeightedReserve (G e) σ p a b C L:=by
  classical
  let A:E₀→Matrix Ix4 Ix4 ℝ:=fun q=>G q.1 q.2
  let U:=O∩(fun q=> (A q).det) ⁻¹' ({0}:Set ℝ)ᶜ
  have AU:U⊆O:=inter_subset_left
  have detC:ContinuousOn (fun q=>(A q).det) O:=(actualMatrix_det_contDiffOn O A gs).continuousOn
  have Uo:IsOpen U:=detC.isOpen_inter_preimage Oo isClosed_singleton.isOpen_compl
  have nonzero(q:E₀)(hq:q∈U):(A q).det≠0:=hq.2
  let cov(i:Ix4)(q:E₀):ℝ:=graphActualClockCovector σ q.2 i
  have DC(i:Ix4):ContinuousOn (cov i) O:=by
    let F:E₀→ℝ:=fun q=>σ q.2
    have f:=σs.fderiv_of_isOpen Oo (m:=∞) (by simp)
    refine ((f.clm_apply (contDiffOn_const (c:=((0,eAxis i):E₀)))).continuousOn).congr ?_
    intro z Z
    let j:E→E₀:=fun z'=> (z.1,z')
    have dj:HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ E) z.2 :=
      (hasFDerivAt_const (c:=z.1) z.2).prodMk (hasFDerivAt_id z.2)
    have ds:=((σs.contDiffAt (Oo.mem_nhds Z)).differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (F∘j) z.2 (eAxis i)=(fderiv ℝ F z) (0,eAxis i)
    exact congrArg (fun u:E→L[ℝ]ℝ=>u (eAxis i)) (ds.comp z.2 dj).fderiv
  have I(i j:Ix4):ContinuousOn (fun z:E₀=>(A z)⁻¹ i j) U:=
    (actualMatrix_inverse_coefficient_contDiffOn U A (fun i j=>(gs i j).mono AU) nonzero i j).continuousOn
  let q:E₀→ℝ:=fun z=>graphActualClockSquare (G z.1) σ z.2
  have qC:ContinuousOn q U:=by
    change ContinuousOn (fun z=> -dotProduct (fun i=>cov i z) ((A z)⁻¹ *ᵥ (fun i=>cov i z))) U
    simp only [Matrix.mulVec,dotProduct]
    exact (continuousOn_finset_sum _ (fun i _=>((DC i).mono AU).mul
      (continuousOn_finset_sum _ (fun j _=>(I i j).mul ((DC j).mono AU))))).neg
  let V:=U∩q⁻¹' Ioi (0:ℝ)
  have Vo:IsOpen V:=qC.isOpen_inter_preimage Uo isOpen_Ioi
  have sub:V⊆O:=fun _ h=>h.1.1
  let K₀:=({0}:Set ℝ)×ˢK
  have K₀c:IsCompact K₀:=isCompact_singleton.prod Kc
  have K₀v:K₀⊆V:=by
    rintro ⟨e,p⟩ ⟨he,hp⟩
    have e0:e=0:=he
    subst e
    exact ⟨⟨kO p hp,det₀ p hp⟩,plus p hp⟩
  obtain ⟨ε₀,εp,inc⟩:=K₀c.exists_cthickening_subset_open Vo K₀v
  let K₁:=Icc (0:ℝ) ε₀×ˢK
  have K₁c:IsCompact K₁:=isCompact_Icc.prod Kc
  have K₁v:K₁⊆V:=by
    rintro ⟨e,p⟩ ⟨he,hp⟩
    apply inc
    refine mem_cthickening_of_dist_le (e,p) (0,p) ε₀ K₀ ⟨rfl,hp⟩ ?_
    rw [dist_eq_norm]
    simpa [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg he.1,he.1] using he.2
  obtain ⟨a,b,C,L,ap,bp,Cp,Lp,all⟩:=
    c30rTod5_one_fixed_actual_temporal_clock_pays_all_original_ambient_jets_on_each_compact_sharp_room
      G σ V K₁ Vo K₁c K₁v (fun i j=>(gs i j).mono sub)
      (fun z hz=>isUnit_iff_ne_zero.mpr (nonzero z hz.1)) (σs.mono sub) (fun z hz=>hz.2)
  refine ⟨ε₀,εp,a,b,C,L,ap,bp,Cp,Lp,?_⟩
  intro e he p hp
  have pair:(e,p)∈K₁:=⟨he,hp⟩
  exact ⟨sub (K₁v pair),isUnit_iff_ne_zero.mpr (nonzero _ (K₁v pair).1),all _ pair⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_actual_native_shrink_family_with_a_temporal_reference_clock_pays_one_uniform_whole_scaled_ambient_angle_reserve
