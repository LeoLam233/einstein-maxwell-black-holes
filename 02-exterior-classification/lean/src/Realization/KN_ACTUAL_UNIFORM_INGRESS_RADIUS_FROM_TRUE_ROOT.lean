import TOD2_REALIZATION_KN_ORIGINAL_BL_OPTICAL_PRICE_R5

/-! At either an extremal or nonextremal true outer root, the same
metric has a uniform physical two-sided collar of positive width. -/
namespace EMClassification.KNConverse
open Set Filter Function Metric
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem kn_actual_one_uniform_outer_ingress_comes_from_actual_root
    (P:Parameters) :
    ∃δ:ℝ,0<δ∧δ≤1∧3*P.M/4≤outer P-δ∧
      ∀r∈Ioo (outer P-δ) (outer P+δ),-radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2 := by
  let b:=outer P
  have S:=kn_original_root_exact_and_nonnegative P b
  have br : 0<b:=P.mass_pos.trans_le S.2.2
  have A0 : 0<radialA P b:=by unfold radialA;positivity
  have D0 : radialDelta P b=0:=by
    rw [S.1]
    change (b-b)*(b-innerRoot P)=0
    simp
  have A : Continuous (radialA P):=by unfold radialA;fun_prop
  have D : Continuous (radialDelta P):=by unfold radialDelta;fun_prop
  let U:Set ℝ:={r|-radialA P r<radialDelta P r∧radialDelta P r<radialA P r/2}
  have Uo : IsOpen U:=(isOpen_lt A.neg D).inter (isOpen_lt D (A.div_const 2))
  have Ub : b∈U:=by
    change -radialA P b<radialDelta P b∧radialDelta P b<radialA P b/2
    rw [D0]
    exact ⟨neg_neg_of_pos A0,half_pos A0⟩
  obtain ⟨ε,ε0,H⟩:=Metric.mem_nhds_iff.mp (Uo.mem_nhds Ub)
  have Mb : 0<b-3*P.M/4:=by linarith only [S.2.2,P.mass_pos]
  let δ:=min (min ε 1) (b-3*P.M/4)
  have δ0 : 0<δ:=lt_min (lt_min ε0 zero_lt_one) Mb
  have dε : δ≤ε:=(min_le_left _ _).trans (min_le_left _ _)
  have d1 : δ≤1:=(min_le_left _ _).trans (min_le_right _ _)
  have dB : δ≤b-3*P.M/4:=min_le_right _ _
  refine ⟨δ,δ0,d1,by linarith only [dB],?_⟩
  intro r R
  have M : r∈ball b ε:=by
    rw [mem_ball,Real.dist_eq,abs_lt]
    apply And.intro
    · have K := R.1
      change b-δ<r at K
      linarith only [K,dε]
    · have K := R.2
      change r<b+δ at K
      linarith only [K,dε]
  have J:=H M
  exact ⟨J.1,J.2.le⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_one_uniform_outer_ingress_comes_from_actual_root
