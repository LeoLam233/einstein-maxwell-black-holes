import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Lindelof

/-! The same measurable spinor has exactly agreeing smooth chart
representatives: a.e. agreement on actual overlaps, continuity of
the true evaluated transition, and positive measure for open sets
give pointwise agreement. A countable cover then gives one a.e.
representative in the actual bundle; no global trivialization. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section

theorem actual_countable_local_representatives_glue
    {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace F] [T2Space F] {μ : Measure X} [μ.IsOpenPosMeasure]
    (fiber : X→Type*) (u : (x : X)→fiber x)
    (V : ℕ→Set X) (openV : ∀ i,IsOpen (V i)) (covers : ∀ x,∃ i,x∈V i)
    (read : (i : ℕ)→(x : X)→fiber x→F) (write : (i : ℕ)→(x : X)→F→fiber x)
    (left : ∀ i x,x∈V i→LeftInverse (write i x) (read i x))
    (rep : ℕ→X→F) (crep : ∀ i,ContinuousOn (rep i) (V i))
    (transC : ∀ i j,ContinuousOn (fun x=>read i x (write j x (rep j x))) (V i∩V j))
    (eq : ∀ i,rep i =ᵐ[μ.restrict (V i)] fun x=>read i x (u x)) :
    ∃ uu : (x : X)→fiber x,(∀ i x,x∈V i→ read i x (uu x)=rep i x) ∧
      (∀ᵐ x ∂μ,uu x=u x) := by
  classical
  have O (i j : ℕ) : EqOn (rep i) (fun x=>read i x (write j x (rep j x))) (V i∩V j) := by
    let W := V i∩V j
    have Wo : IsOpen W := (openV i).inter (openV j)
    have e₀ : rep i =ᵐ[μ.restrict W] fun x=>read i x (u x) :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (eq i)
    have e₁ : rep j =ᵐ[μ.restrict W] fun x=>read j x (u x) :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (eq j)
    have E : rep i =ᵐ[μ.restrict W] fun x=>read i x (write j x (rep j x)) := by
      filter_upwards [e₀,e₁,ae_restrict_mem (μ:=μ) Wo.measurableSet] with x h₀ h₁ hx
      change rep i x=read i x (u x) at h₀
      change rep j x=read j x (u x) at h₁
      rw [h₀,h₁,left j x hx.2 (u x)]
    exact MeasureTheory.Measure.eqOn_of_ae_eq E ((crep i).mono inter_subset_left) (transC i j)
      (by rw [Wo.interior_eq]; exact subset_closure)
  choose k hk using covers
  let uu : (x : X)→fiber x := fun x=>write (k x) x (rep (k x) x)
  have r (i : ℕ) (x : X) (hx : x∈V i) : read i x (uu x)=rep i x :=
    (O i (k x) ⟨hx,hk x⟩).symm
  have e (i : ℕ) : ∀ᵐ x ∂μ.restrict (V i),uu x=u x := by
    filter_upwards [eq i,ae_restrict_mem (μ:=μ) (openV i).measurableSet] with x h hx
    exact (left i x hx).injective ((r i x hx).trans h)
  have h (i : ℕ) : ∀ᵐ x ∂μ,x∈V i→uu x=u x :=
    (ae_restrict_iff' (openV i).measurableSet).mp (e i)
  refine ⟨uu,r,?_⟩
  exact (ae_all_iff.mpr h).mono (fun x hx=>hx (k x) (hk x))

#print axioms actual_countable_local_representatives_glue
end
end EMClassification.Tod3.SpinWeak
