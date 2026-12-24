import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Ordinary constructions used in the physical partition:
linear L² composition with a measure-preserving map and
norm-preserving extension of the true restricted representative
by zero. The a.e. representatives are retained explicitly. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem actualFilling_indicator_preserves_restricted_ae
    (μ : Measure X) (S : Set X) (SM : MeasurableSet S)
    (f g : X→ℝ) (G : f=ᵐ[μ.restrict S] g) :
    S.indicator f=ᵐ[μ] S.indicator g := by
  classical
  filter_upwards [(ae_restrict_iff' SM).mp G] with x hx
  by_cases h : x∈S
  · rw [indicator_of_mem h,indicator_of_mem h,hx h]
  · rw [indicator_of_notMem h,indicator_of_notMem h]

def actualFillingL2ExtendZero (μ : Measure X) (S : Set X) (SM : MeasurableSet S) :
    Lp ℝ 2 (μ.restrict S)→L[ℝ] Lp ℝ 2 μ := by
  classical
  let P := fun g : Lp ℝ 2 (μ.restrict S)=>
    (memLp_indicator_iff_restrict SM).mpr (Lp.memLp g)
  let E := fun g : Lp ℝ 2 (μ.restrict S)=>(P g).toLp (S.indicator g)
  let L : Lp ℝ 2 (μ.restrict S)→ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := E
    map_add' := by
      intro f g
      apply Lp.ext
      have a := actualFilling_indicator_preserves_restricted_ae μ S SM
        ((f+g : Lp ℝ 2 (μ.restrict S)) : X→ℝ) (fun x=>f x+g x) (Lp.coeFn_add f g)
      filter_upwards [(P (f+g)).coeFn_toLp,(P f).coeFn_toLp,(P g).coeFn_toLp,
        Lp.coeFn_add (E f) (E g),a] with x j h k b A
      change E (f+g) x=(E f+E g) x
      rw [j,b]
      change S.indicator (⇑(f+g)) x=E f x+E g x
      rw [show E f x=S.indicator f x from h,show E g x=S.indicator g x from k,A]
      by_cases hx : x∈S <;> simp [hx]
    map_smul' := by
      intro r f
      apply Lp.ext
      have a := actualFilling_indicator_preserves_restricted_ae μ S SM
        ((r • f : Lp ℝ 2 (μ.restrict S)) : X→ℝ) (fun x=>r • f x) (Lp.coeFn_smul r f)
      filter_upwards [(P (r • f)).coeFn_toLp,(P f).coeFn_toLp,Lp.coeFn_smul r (E f),a]
        with x j h b A
      change E (r • f) x=(r • E f) x
      rw [j,b,A]
      change _ = r • E f x
      rw [h]
      by_cases hx : x∈S <;> simp [hx] }
  refine L.mkContinuous 1 (fun g=>?_ )
  change ‖E g‖ ≤ 1*‖g‖
  rw [one_mul]
  apply le_of_eq
  change ‖(P g).toLp (S.indicator g)‖=‖g‖
  rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict SM,Lp.norm_def]

theorem actualFilling_L2_extend_zero_reads_exactly
    (μ : Measure X) (S : Set X) (SM : MeasurableSet S) (g : Lp ℝ 2 (μ.restrict S)) :
    (actualFillingL2ExtendZero μ S SM g : X→ℝ)=ᵐ[μ] S.indicator g :=
  ((memLp_indicator_iff_restrict SM).mpr (Lp.memLp g)).coeFn_toLp

def actualFillingL2ComposePreserving (μ : Measure X) (ν : Measure Y)
    (q : X→Y) (Q : MeasurePreserving q μ ν) :
    Lp ℝ 2 ν→L[ℝ] Lp ℝ 2 μ := by
  let E := Lp.compMeasurePreserving (E:=ℝ) (p:=2) q Q
  let L : Lp ℝ 2 ν→ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun:=E
      map_add':=E.map_add
      map_smul' := by
        intro r u
        apply Lp.ext
        have c := Q.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul r u)
        filter_upwards [Lp.coeFn_compMeasurePreserving (r • u) Q,
          Lp.coeFn_compMeasurePreserving u Q,Lp.coeFn_smul r (E u),c] with x j h k l
        change E (r • u) x=(r • E u) x
        rw [j,k]
        change (r • u) (q x) = r • E u x
        exact l.trans (congrArg (fun c : ℝ=>r • c) h.symm) }
  exact L.mkContinuous 1 (fun u=>by
    change ‖E u‖ ≤ 1*‖u‖
    rw [Lp.norm_compMeasurePreserving,one_mul])

theorem actualFilling_L2_compose_reads_exactly (μ : Measure X) (ν : Measure Y)
    (q : X→Y) (Q : MeasurePreserving q μ ν) (g : Lp ℝ 2 ν) :
    (actualFillingL2ComposePreserving μ ν q Q g : X→ℝ)=ᵐ[μ] (g ∘ q) :=
  Lp.coeFn_compMeasurePreserving g Q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_L2_extend_zero_reads_exactly
#print axioms EMClassification.Tod4.actualFilling_L2_compose_reads_exactly