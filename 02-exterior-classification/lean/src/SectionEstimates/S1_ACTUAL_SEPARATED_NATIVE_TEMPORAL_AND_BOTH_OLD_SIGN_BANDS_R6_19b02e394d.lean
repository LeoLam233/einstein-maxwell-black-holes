import TOD4_TOD5_S1_ACTUAL_FINITE_LIFTED_NATIVE_PATH_REGISTERS_ONE_PHYSICAL_WORD_WITH_ITS_CONTINUOUS_SOURCE_R5
import TOD4_S1_ACTUAL_TEMPORAL_SAME_PATH_SMOOTH_AVERAGE_MARGIN_R3

open Set Filter Function Topology MeasureTheory EMClassification.WedgeEdge
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def actualS1SeparatedNativeTemporalPathSystem
    {H : ClassificationInput (M:=M) (S:=S)} {V : (x : M)→TVec x} {ε : ℝ}
    (π : X→M) (U : Set X) (K Z : Set M) (PK : MapsTo π U K) (PZ : MapsTo π U Z)
    (B : ℝ) (B0 : 0≤B)
    (cap : ∀ W : ActualS1WidenedFiniteUnitWord H V ε K,
      MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z→W.t W.n≤B) :
    TemporalPathLengthSystem U :=
  { path := fun a b l=>ActualS1LiftedNativeWiderPath H V ε π U a.val b.val l
    reflect := fun a=>.constant a.property
    compose := fun A B=>A.trans B
    lengthBound := B
    nonnegBound := B0
    bounded := fun A=>by
      obtain ⟨W,c,L,_,_,_,U,read⟩ := A.actualS1_same_lifted_native_path_registers_exact_physical_word_and_source K PK
      have Z₀ : MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z := by
        intro t T
        have E : π (c t)=W.curve t := read T
        exact E ▸ PZ (U T)
      exact L ▸ cap W Z₀ }

set_option maxHeartbeats 1600000 in
/-- The rough temporal function in the actual separated source
has the true path-growth and strict signs, with no use of an
ambient curve not lifted to that source. Its upper bound is
paid by the same physical length, and its lower semicontinuity
uses the same inverse-box terminal perturbation. -/
theorem ClassificationInput.actualS1_same_native_temporal_path_value_in_the_separated_source
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (ε : ℝ)
    (π : X→M) (U F P : Set X) (FO : IsOpen F)
    (K Z : Set M) (PK : MapsTo π U K) (PZ : MapsTo π U Z)
    (KT : ∀ z∈K,H.g z (V z) (V z)<0)
    (VS : ∀ q y,y∈(extChartAt STModel q).target→ContDiffAt ℝ ∞ (writtenTime V q) y)
    (B C : ℝ) (B0 : 0≤B) (BC : B<C)
    (cap : ∀ W : ActualS1WidenedFiniteUnitWord H V ε K,
      MapsTo W.curve (Icc (0:ℝ) (W.t W.n)) Z→W.t W.n≤B)
    (sep : ∀ (W : ActualS1WidenedFiniteUnitWord H V ε K) (c : ℝ→X),
      Continuous c→MapsTo c (Icc (0:ℝ) (W.t W.n)) U→
      EqOn (π∘c) W.curve (Icc (0:ℝ) (W.t W.n))→c 0∈F→c (W.t W.n)∉P) :
    let Q := actualS1SeparatedNativeTemporalPathSystem π U K Z PK PZ B B0 cap
    let A : Set U := Subtype.val ⁻¹' F
    let D : Set U := Subtype.val ⁻¹' P
    let v := temporalValue Q A C
    LowerSemicontinuous v ∧ (∀ x,0≤v x ∧ v x≤B+C) ∧
    (∀ a b : U,∀ l,ActualS1LiftedNativeWiderPath H V ε π U a.val b.val l→v a+l≤v b) ∧
    (∀ x∈A,(C-B)/2≤v x-(C+B)/2) ∧ (∀ x∈D,v x-(C+B)/2≤-(C-B)/2) := by
  classical
  intro Q A D v
  have C0 : 0≤C := B0.trans BC.le
  have Ao : IsOpen A := FO.preimage continuous_subtype_val
  have L : LowerSemicontinuous v := by
    apply actualS1_temporal_path_value_lowerSemicontinuous Q A Ao C C0
    intro a b d W N t T
    change ActualS1LiftedNativeWiderPath H V ε π U a.val b.val d at W
    have N' : a.val≠b.val∨d≠0 := N.elim (fun E=>Or.inl (fun eq=>E (Subtype.ext eq))) Or.inr
    exact continuous_subtype_val.continuousAt.tendsto.eventually
      (W.actualS1_true_lifted_wider_path_has_robust_terminal_in_same_source N'
        (fun x X=>KT _ (PK X)) VS t T)
  have Wsep (a : U) (ha : a∈A) (b : U) (hb : b∈D) (l : ℝ) : ¬Q.path a b l := by
    intro W
    change ActualS1LiftedNativeWiderPath H V ε π U a.val b.val l at W
    obtain ⟨W,c,_,CC,F,P,CU,CP⟩ := W.actualS1_same_lifted_native_path_registers_exact_physical_word_and_source K PK
    exact sep W c CC CU CP (F.symm ▸ ha) (P.symm ▸ hb)
  have sign := temporal_value_original_sets_have_gap Q A D C BC Wsep
  exact ⟨L,actualS1_temporal_same_path_value_nonnegative_bounded Q A C C0,
    (fun a b l W=>temporal_value_increases_by_actual_length Q A C C0 (x:=a) (y:=b) W),sign.1,sign.2⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_native_temporal_path_value_in_the_separated_source
