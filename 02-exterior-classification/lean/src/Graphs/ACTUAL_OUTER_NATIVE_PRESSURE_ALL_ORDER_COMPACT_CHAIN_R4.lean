import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PRESSURE_PARAMETER_COMPACT_JETS_R4
import Mathlib.Analysis.Calculus.ContDiff.Bounds

open Set Filter Function Matrix Metric
open scoped Topology Matrix ContDiff BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- Every finite derivative order of the actual universal pressure is
bounded on the same compact parameter chamber, uniformly before picking
a far annulus or a graph. -/
theorem actualOuter_true_pressure_parameter_compact_all_finite_orders
    (R e : ℝ) (e0 : 0<e) (k : ℕ) (i : Ix3) :
    let K := closedBall (0:ActualOuterAnnularPressureData) R ∩
      {z | e≤1-actualOuterPressureDataNormSquare z}
    ∃ C>0,∀ j≤k,∀ z∈K,‖iteratedFDeriv ℝ j (actualOuterPressureDataRow i) z‖≤C := by
  intro K
  obtain ⟨q,Uo,S⟩ := actualOuter_parameter_pressure_room_has_true_smooth_rows
  have Cq : Continuous (fun z=>1-actualOuterPressureDataNormSquare z) :=
    continuous_const.sub q.continuous
  have Kc : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Cq)
  let O := {z | 0<1-actualOuterPressureDataNormSquare z}
  have sub : K⊆O := fun _ z=>e0.trans_le z.2
  have bounds (j : ℕ) : ∃ B≥0,∀ z∈K,
      ‖iteratedFDeriv ℝ j (actualOuterPressureDataRow i) z‖≤B := by
    have J : ContinuousOn (iteratedFDeriv ℝ j (actualOuterPressureDataRow i)) O :=
      ContinuousOn.continuousOn_iteratedFDeriv (S i) Uo (by simp)
    obtain ⟨B,hB⟩ := Kc.exists_bound_of_continuousOn (J.mono sub)
    exact ⟨max B 0,le_max_right _ _,fun z hz=>(hB z hz).trans (le_max_left _ _)⟩
  choose B B0 hB using bounds
  let A := (Finset.range (k+1)).sum B
  have A0 : 0≤A := Finset.sum_nonneg (fun j _=>B0 j)
  refine ⟨A+1,by linarith only [A0],fun j jk z Z=>?_⟩
  have J : j∈Finset.range (k+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le jk)
  have Jb : B j≤A := Finset.single_le_sum (fun j _=>B0 j) J
  exact (hB j z Z).trans (Jb.trans (le_add_of_nonneg_right zero_le_one))

/-- Precomposition only uses the true ambient coefficient jets, on an open
domain of independent space and slope. It never spends a derivative of
the unknown height or assumes an already controlled Hessian. -/
theorem actualOuter_native_pressure_uniform_chain_on_same_parameter_family
    {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : J→E→ActualOuterAnnularPressureData) (U : Set E) (Uo : IsOpen U)
    (R e D : ℝ) (e0 : 0<e) (k : ℕ) (i : Ix3)
    (S : ∀ a,ContDiffOn ℝ ∞ (P a) U)
    (V : ∀ a,MapsTo (P a) U (closedBall (0:ActualOuterAnnularPressureData) R ∩
      {z | e≤1-actualOuterPressureDataNormSquare z}))
    (Jp : ∀ a,∀ x∈U,∀ j : ℕ,1≤j→j≤k→‖iteratedFDeriv ℝ j (P a) x‖≤D^j) :
    ∃ C>0,∀ a,∀ x∈U,∀ j≤k,
      ‖iteratedFDeriv ℝ j (actualOuterPressureDataRow i∘P a) x‖≤j.factorial*C*D^j := by
  obtain ⟨_,Oo,F⟩ := actualOuter_parameter_pressure_room_has_true_smooth_rows
  obtain ⟨C,C0,BC⟩ := actualOuter_true_pressure_parameter_compact_all_finite_orders R e e0 k i
  refine ⟨C,C0,fun a x X j Jj=>?_⟩
  let K := closedBall (0:ActualOuterAnnularPressureData) R ∩
    {z | e≤1-actualOuterPressureDataNormSquare z}
  let O := {z | 0<1-actualOuterPressureDataNormSquare z}
  let G := actualOuterPressureDataRow i
  have V' : MapsTo (P a) U O := fun y Y=>e0.trans_le (V a Y).2
  have zK : P a x∈K := V a X
  have zO : P a x∈O := V' X
  have hG : ContDiffOn ℝ ∞ G O := F i
  have hGc : ContDiffAt ℝ ∞ G (P a x) := hG.contDiffAt (Oo.mem_nhds zO)
  have hP : ContDiffAt ℝ ∞ (P a) x := (S a).contDiffAt (Uo.mem_nhds X)
  have At : ContDiffAt ℝ ∞ (G∘P a) x := hGc.comp x hP
  have PA (l : ℕ) (L1 : 1≤l) (LJ : l≤j) :
      ‖iteratedFDerivWithin ℝ l (P a) U x‖≤D^l := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn (hP.of_le (by simp)) X]
    exact Jp a x X l L1 (LJ.trans Jj)
  have GA (l : ℕ) (L : l≤j) :
      ‖iteratedFDerivWithin ℝ l G O (P a x)‖≤C := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Oo.uniqueDiffOn (hGc.of_le (by simp)) zO]
    exact BC l (L.trans Jj) (P a x) zK
  have bound := norm_iteratedFDerivWithin_comp_le hG (S a) (n:=j) (by simp)
    Oo.uniqueDiffOn Uo.uniqueDiffOn V' X GA PA
  rwa [iteratedFDerivWithin_eq_iteratedFDeriv Uo.uniqueDiffOn (At.of_le (by simp)) X] at bound

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_true_pressure_parameter_compact_all_finite_orders
#print axioms EMClassification.Tod4.actualOuter_native_pressure_uniform_chain_on_same_parameter_family
