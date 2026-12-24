import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_CLOSED_JET_FROM_ACTUAL_UNIFORM_LIMIT_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_FINITE_HOLDER_HEIGHT_LIMIT_GLUE_R2
import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_TRUE_GLOBAL_C2_FROM_CARRIER_R3

/-! All thirteen scalar jet slots in every genuine native
chart converge along one subsequence. Their common physical
height is point normalized and its exact closed chart jets
survive; this is the large Hölder compactness actually needed
for the compact inverse and continuation. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
noncomputable section
variable {B ι : Type*} [TopologicalSpace B] [Finite ι]

abbrev ActualFillingHolderJetIndex := Unit⊕(Ix3⊕(Ix3×Ix3))

def actualFilling_closed_jet_ChIndex
    {S : Set SpaceModel} (α : ℝ) (u : ActualFillingClosedHolderJet S α) :
    ActualFillingHolderJetIndex→actualGraphHolderSubmodule S α
  | .inl _ => u.val.1
  | .inr (.inl i) => actualFillingLocalHolderFirst S α i u.val
  | .inr (.inr ⟨i,j⟩) => actualFillingLocalHolderSecond S α i j u.val

set_option maxHeartbeats 4400000 in
theorem actualFilling_actual_global_Holder_jet_compactness
    (A : ActualFillingHolderAtlas B ι) (x₀ : B) (α C : ℝ) (α₀ : 0<α) (C₀ : 0≤C)
    (K : ∀ i,IsCompact (A.core i))
    (u : ℕ→ActualFillingNormalizedHolderDomain A α x₀)
    (H : ∀ n i a x,|(actualFilling_closed_jet_ChIndex α ((u n).val.2 i) a).val.1 x|≤C)
    (Q : ∀ n i a x y,
      |(actualFilling_closed_jet_ChIndex α ((u n).val.2 i) a).val.1 x-
        (actualFilling_closed_jet_ChIndex α ((u n).val.2 i) a).val.1 y|≤C*(dist x y)^α) :
    ∃ r : ℕ→ℕ,∃ v : ActualFillingNormalizedHolderDomain A α x₀,
      StrictMono r ∧
      TendstoUniformly (fun n x=>(u (r n)).val.1 x) v.val.1 atTop ∧
      ∀ i a,Tendsto (fun n=>(actualFilling_closed_jet_ChIndex α ((u (r n)).val.2 i) a).val.1) atTop
        (𝓝 (actualFilling_closed_jet_ChIndex α (v.val.2 i) a).val.1) := by
  classical
  let I := ι×ActualFillingHolderJetIndex
  let X : I→Type _ := fun i=>A.core i.1
  let _ : ∀ t : I,MetricSpace (X t) := fun _=>inferInstance
  let _ : ∀ t : I,CompactSpace (X t) := fun t=>isCompact_iff_compactSpace.mp (K t.1)
  let f : ℕ→∀ t : I,X t→ᵇℝ := fun n t=>(actualFilling_closed_jet_ChIndex α ((u n).val.2 t.1) t.2).val.1
  obtain ⟨r,g,rM,gL,gB,gH⟩ := actualFilling_same_finite_Holder_jet_subsequence f α α₀
    (fun _=>C) (fun _=>C₀) (fun n t x=>H n t.1 t.2 x) (fun n t x y=>Q n t.1 t.2 x y)
  let P (t : I) : actualGraphHolderSubmodule (X t) α :=
    actualGraphHolderBundle α (g t) (g t).continuous C C (gB t) (gH t)
  have Pread (t : I) : (P t).val.1=g t :=
    BoundedContinuousFunction.ext (fun x=>actualGraphHolderBundle_value α (g t) (g t).continuous C C _ _ x)
  let a₀ : ActualFillingHolderJetIndex := .inl ()
  let a₁ (i : Ix3) : ActualFillingHolderJetIndex := .inr (.inl i)
  let a₂ (i j : Ix3) : ActualFillingHolderJetIndex := .inr (.inr (i,j))
  have R (q : ι) :
      ∃ v : ActualFillingClosedHolderJet (A.core q) α,
        v.val.1=P (q,a₀) ∧ (∀ i,actualFillingLocalHolderFirst _ α i v.val=P (q,a₁ i)) ∧
        ∀ i j,actualFillingLocalHolderSecond _ α i j v.val=P (q,a₂ i j) := by
    refine actualFilling_closed_chart_jet_retains_actual_uniform_slot_limits α (fun n=>(u (r n)).val.2 q)
      (P (q,a₀)) (fun i=>P (q,a₁ i)) (fun i j=>P (q,a₂ i j)) ?_ ?_ ?_
    · rw [Pread]
      exact gL (q,a₀)
    · intro i
      rw [Pread]
      exact gL (q,a₁ i)
    · intro i j
      rw [Pread]
      exact gL (q,a₂ i j)
  choose V V₀ V₁ V₂ using R
  let qn := fun n x=>(u (r n)).val.1 x
  have qread (n : ℕ) (i : ι) (x : A.core i) : f (r n) (i,a₀) x=qn n ((A.chart i).symm x.val) :=
    ((actualFilling_holder_domain_same_physical_reads A α x₀ (u (r n))).2 i x).symm
  obtain ⟨q,qL,qR⟩ := actualFilling_finite_written_height_limits_glue_same_physical_uniform A qn
    (fun n i=>f (r n) (i,a₀)) (fun i=>g (i,a₀)) qread (fun i=>gL (i,a₀))
  have qC : Continuous q := qL.continuous ((Eventually.of_forall (fun n=>(u (r n)).val.1.continuous)).frequently)
  have qb (x : B) : |q x|≤C := by
    obtain ⟨i,ix,iy⟩ := A.cover x
    let y : A.core i := ⟨A.chart i x,interior_subset iy⟩
    have Z := qR i y
    change g (i,a₀) y=q ((A.chart i).symm (A.chart i x)) at Z
    rw [(A.chart i).left_inv ix] at Z
    rw [←Z]
    exact gB (i,a₀) y
  have q0 : q x₀=0 := by
    have Y := qL.tendsto_at x₀
    have Z : (fun n=>qn n x₀) = fun _=>0 := by
      funext n
      exact (actualFilling_holder_domain_same_physical_reads A α x₀ (u (r n))).1
    rw [Z] at Y
    exact tendsto_nhds_unique Y tendsto_const_nhds
  have Db (x y : B) : dist (q x) (q y)≤2*C := by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith only [qb x,qb y])
  let bcf : B→ᵇℝ := BoundedContinuousFunction.mkOfBound ⟨q,qC⟩ (2*C) Db
  let v : ActualFillingNormalizedHolderDomain A α x₀ := ⟨(bcf,V),by
    intro T
    rcases T with w|_
    · rcases w with ⟨i,y⟩
      change q ((A.chart i).symm y.val)-(V i).val.1.val.1 y=0
      rw [V₀,Pread,qR,sub_self]
    · exact q0⟩
  refine ⟨r,v,rM,qL,?_⟩
  intro i t
  rcases t with _|j|⟨j,k⟩
  · change Tendsto (fun n=>f (r n) (i,a₀)) atTop (𝓝 ((V i).val.1.val.1))
    rw [V₀,Pread]
    exact gL (i,a₀)
  · change Tendsto (fun n=>f (r n) (i,a₁ j)) atTop
      (𝓝 ((actualFillingLocalHolderFirst (A.core i) α j (V i).val).val.1))
    rw [V₁,Pread]
    exact gL (i,a₁ j)
  · change Tendsto (fun n=>f (r n) (i,a₂ j k)) atTop
      (𝓝 ((actualFillingLocalHolderSecond (A.core i) α j k (V i).val).val.1))
    rw [V₂,Pread]
    exact gL (i,a₂ j k)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_actual_global_Holder_jet_compactness