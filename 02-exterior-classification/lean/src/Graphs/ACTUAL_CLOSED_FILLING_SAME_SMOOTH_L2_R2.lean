import TOD4_GRAPH_ACTUAL_CLOSED_FILLING_SMOOTH_PARTITION_R2
import TOD4_GRAPH_ACTUAL_PHYSICAL_ATLAS_NULL_TRANSFER_R3

/-! Finite physical localization returns one global smooth
representative of the exact variational L² solution on the
closed filling. The cover partition is subordinate to the
actual three-dimensional smooth charts. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]

theorem actualGraph_closed_filling_same_smooth_L2
    (A : ActualSpatialMetricAtlas B) (u : B→ℝ)
    (localU : ∀ p : B,∃ U : Opens B,p∈U ∧ ∃ v : B→ℝ,
      ContMDiffOn CutModel 𝓘(ℝ) ∞ v U ∧ v=ᵐ[A.volume.restrict U] u) :
    ∃ q : B→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ q ∧ q=ᵐ[A.volume] u ∧
      ∀ (U : Opens B) (v : B→ℝ),ContMDiffOn CutModel 𝓘(ℝ) ∞ v U→
        v=ᵐ[A.volume.restrict U] u→EqOn q v U := by
  classical
  choose U pU v vv ve using localU
  obtain ⟨w,N,ws,unit⟩ := actualGraph_closed_filling_finite_smooth_partition (fun p=>(U p : Set B))
    (fun p=>(U p).isOpen) pU
  let Q := fun x=>∑ p∈N,w p x*v p x
  have P (p : B) (hp : p∈N) : ContMDiff CutModel 𝓘(ℝ) ∞ (fun x=>w p x*v p x) := by
    intro x
    by_cases hx : x∈U p
    · exact (ws p hp).1.contMDiffAt.mul ((vv p).contMDiffAt ((U p).isOpen.mem_nhds hx))
    · have K := (ws p hp).2.2.1
      have nx : x∈(tsupport (w p))ᶜ := fun h=>hx (K h)
      have nb : ∀ᶠ y in 𝓝 x,y∉tsupport (w p) := (isClosed_tsupport _).isOpen_compl.mem_nhds nx
      have ev : (fun y=>w p y*v p y)=ᶠ[𝓝 x] (fun _=>(0:ℝ)) := nb.mono (fun y hy=>by
        change w p y*v p y=0
        rw [image_eq_zero_of_notMem_tsupport hy,zero_mul])
      exact (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ev
  have QS : ContMDiff CutModel 𝓘(ℝ) ∞ Q := by
    have Qn (S : Finset B) (s : S⊆N) : ContMDiff CutModel 𝓘(ℝ) ∞ (fun x=>∑ p∈S,w p x*v p x) := by
      induction S using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using (contMDiff_const :
          ContMDiff CutModel 𝓘(ℝ) ∞ (fun _ : B=>(0:ℝ)))
      | @insert j S h ih =>
        simp only [Finset.sum_insert h]
        exact (P j (s (Finset.mem_insert_self _ _))).add (ih (fun p hp=>s (Finset.mem_insert_of_mem hp)))
    exact Qn N Subset.rfl
  have qAe : Q=ᵐ[A.volume] u := by
    have E : ∀ᵐ x ∂A.volume,∀ p : N,x∈U p.val→v p.val x=u x := ae_all_iff.mpr
      (fun p=>(ae_restrict_iff' (U p.val).isOpen.measurableSet).mp (ve p.val))
    filter_upwards [E] with x e
    unfold Q
    have R (p : B) (hp : p∈N) : w p x*v p x=w p x*u x := by
      by_cases hx : x∈U p
      · rw [e ⟨p,hp⟩ hx]
      · have H : x∉tsupport (w p) := fun m=>hx ((ws p hp).2.2.1 m)
        simp only [image_eq_zero_of_notMem_tsupport H,zero_mul]
    rw [Finset.sum_congr rfl R,←Finset.sum_mul,unit,one_mul]
  refine ⟨Q,QS,qAe,?_⟩
  intro V p ps same
  have qV : Q=ᵐ[A.volume.restrict V] u := ae_restrict_of_ae qAe
  have eq : Q=ᵐ[A.volume.restrict V] p := qV.trans same.symm
  let _ : A.volume.IsOpenPosMeasure := ⟨fun _ O n=>(actualGraph_physical_atlas_open_positive A _ O n).ne'⟩
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq eq V.isOpen QS.continuous.continuousOn ps.continuousOn

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_closed_filling_same_smooth_L2
