import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.OpenPos

namespace EMClassification.Tod4
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

private theorem sameAngularLocalRepresentative
    {C : Type*} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
    (μ : Measure C) (openMass : ∀ V:Set C,IsOpen V→V.Nonempty→0<μ V)
    (V : Set C) (Vo : IsOpen V) (f g : C→ℝ)
    (fc : ContinuousOn f V) (gc : ContinuousOn g V)
    (aeSame : f=ᵐ[μ.restrict V] g) : EqOn f g V := by
  intro x X
  by_contra neq
  let O : Set ℝ := ({0}:Set ℝ)ᶜ
  let S := V∩(fun y=>f y-g y) ⁻¹' O
  have So : IsOpen S := (fc.sub gc).isOpen_inter_preimage Vo isClosed_singleton.isOpen_compl
  have sx : x∈S := ⟨X,by simpa only [O,mem_preimage,mem_compl_iff,mem_singleton_iff,sub_eq_zero] using neq⟩
  have empty : ∀ᵐ y ∂μ.restrict V, y∉S := aeSame.mono (fun y Eq h=>by
    exact h.2 (by simpa only [mem_preimage,O,mem_compl_iff,mem_singleton_iff,sub_eq_zero] using Eq))
  have m₀ : (μ.restrict V) S=0 := by
    have h : (μ.restrict V) {y:C|y∈S}=0 := by
      simpa only [not_not] using (ae_iff.mp empty)
    rwa [show {y:C|y∈S}=S by ext; rfl] at h
  have m : μ S=0 := by
    rwa [Measure.restrict_apply So.measurableSet,inter_eq_left.mpr inter_subset_left] at m₀
  exact (ne_of_gt (openMass S So ⟨x,sx⟩)) m

local notation "A₂" => ℝ×ℝ
local notation "IA" => modelWithCornersSelf ℝ A₂

/-- Glue genuine local elliptic representatives of the one same angular
weak solution using the same physical area measure. Its full support in
real open rooms turns a.e. equality on each overlap into exact equality.
The resulting scalar retains the original weak function, every real
local germ, and any a.e. nonnegativity and nonvanishing. -/
theorem c30rTod5_the_same_measured_angular_weak_solution_and_all_its_original_local_representatives_produce_one_global_smooth_density
    {C : Type*} [TopologicalSpace C] [ChartedSpace A₂ C] [IsManifold IA ∞ C]
    [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
    (μ : Measure C) (openMass : ∀ V : Set C,IsOpen V→V.Nonempty→0<μ V)
    (u : C→ℝ) (V : C→Set C) (Vo : ∀ i,IsOpen (V i)) (owns : ∀ i,i∈V i)
    (r : C→C→ℝ) (rs : ∀ i,ContMDiffOn IA 𝓘(ℝ) ∞ (r i) (V i))
    (repr : ∀ i,r i=ᵐ[μ.restrict (V i)] u) :
    ∃ f : C→ℝ,ContMDiff IA 𝓘(ℝ) ∞ f ∧ f=ᵐ[μ] u ∧
      (∀ i,EqOn f (r i) (V i)) ∧
      ((∀ᵐ x ∂μ,0≤u x)→∀ x,0≤f x) ∧
      ((¬ u=ᵐ[μ] fun _=>0)→∃ x,f x≠0) := by
  classical
  have eq (i j : C) : EqOn (r i) (r j) (V i∩V j) := by
    have ri : r i=ᵐ[μ.restrict (V i∩V j)] u :=
      (repr i).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
    have rj : r j=ᵐ[μ.restrict (V i∩V j)] u :=
      (repr j).filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))
    exact sameAngularLocalRepresentative μ openMass (V i∩V j) ((Vo i).inter (Vo j))
      (r i) (r j) ((rs i).continuousOn.mono inter_subset_left) ((rs j).continuousOn.mono inter_subset_right)
      (ri.trans rj.symm)
  let f : C→ℝ := fun x=>r x x
  have localEq (i : C) : EqOn f (r i) (V i) := fun x X=>eq x i ⟨owns x,X⟩
  have fS : ContMDiff IA 𝓘(ℝ) ∞ f := by
    intro x
    have he : f=ᶠ[𝓝 x] r x := by
      filter_upwards [(Vo x).eventually_mem (owns x)] with y Y
      exact localEq x Y
    exact ((rs x).contMDiffAt ((Vo x).mem_nhds (owns x))).congr_of_eventuallyEq he
  have cover : (univ : Set C)⊆⋃ i,V i := fun x _=>mem_iUnion.mpr ⟨x,owns x⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover V Vo cover
  have aeRoom (i : C) : ∀ᵐ y ∂μ,y∈V i→f y=u y := by
    apply (ae_restrict_iff' (Vo i).measurableSet).mp
    filter_upwards [repr i,ae_restrict_mem (Vo i).measurableSet] with y a Y
    exact (localEq i Y).trans a
  have all : ∀ᵐ y ∂μ,∀ i:I,y∈V i.val→f y=u y :=
    ae_all_iff.mpr (fun i=>aeRoom i.val)
  have fae : f=ᵐ[μ] u := all.mono (fun x X=>by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hI (mem_univ x))
    obtain ⟨Ih,Vh⟩ := mem_iUnion.mp hi
    exact X ⟨i,Ih⟩ Vh)
  refine ⟨f,fS,fae,localEq,?_,?_⟩
  · intro up x
    by_contra! hx
    let A : Set C := {y|f y<0}
    have Ao : IsOpen A := isOpen_lt fS.continuous continuous_const
    have neg : ∀ᵐ y ∂μ,y∉A := by
      filter_upwards [up,fae] with y py ey a
      change f y<0 at a
      exact (not_lt_of_ge py) (ey ▸ a)
    have a₀ : μ A=0 := by
      have h : μ {y:C|y∈A}=0 := by simpa only [not_not] using (ae_iff.mp neg)
      rwa [show {y:C|y∈A}=A by ext; rfl] at h
    exact (ne_of_gt (openMass A Ao ⟨x,hx⟩)) a₀
  · intro uz
    by_contra! well
    exact uz (fae.symm.trans (Eventually.of_forall well))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_measured_angular_weak_solution_and_all_its_original_local_representatives_produce_one_global_smooth_density