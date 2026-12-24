import TOD4_GRAPH_ACTUAL_FILLING_HOLDER_CLOSED_LOCAL_JET_R9
import TOD4_GRAPH_APPENDIX_ACTUAL_FULL_DERIVATIVE_R2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! On the genuine chart interior the closed FTC carrier reads
as the ordinary first/second derivatives of its very same
function. The clamped path is only used to construct a continuous
representative of each axis segment on the fixed closed patch. -/
namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace
open scoped Topology BigOperators
noncomputable section

def actualFillingHolderWriteValue {S : Set SpaceModel} (α : ℝ)
    (u : actualGraphHolderSubmodule S α) (x : SpaceModel) : ℝ := by
  classical
  exact if h : x∈S then u.val.1 ⟨x,h⟩ else 0

theorem actualFilling_holder_FTC_reads_one_true_axis_derivative
    {S : Set SpaceModel} (α : ℝ) (u v : actualGraphHolderSubmodule S α)
    (x : SpaceModel) (xS : x∈interior S) (i : Ix3)
    (FTC : ∀ T : ActualFillingHolderAxisSegment S, T.axis=i→
      u.val.1 (T.path T.right)-u.val.1 (T.path T.left)=
      ∫ t in T.left..T.right,v.val.1 (T.path t)) :
    HasDerivAt (fun t : ℝ=>actualFillingHolderWriteValue α u (x+t • endUnitAxis i))
      (v.val.1 ⟨x,interior_subset xS⟩) 0 := by
  classical
  obtain ⟨r,r₀,rS⟩ := Metric.isOpen_iff.mp isOpen_interior x xS
  let d := r/2
  have d₀ : 0<d := half_pos r₀
  let c := fun t : ℝ=> max (-d) (min t d)
  have cC : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have cB (t : ℝ) : c t∈Icc (-d) d :=
    ⟨le_max_left _ _,max_le (by linarith only [d₀]) (min_le_right _ _)⟩
  have cE (t : ℝ) (h : t∈Icc (-d) d) : c t=t := by
    unfold c
    rw [min_eq_left h.2,max_eq_right h.1]
  have basis : ‖endUnitAxis i‖=1 := by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one i
  have L (t : ℝ) : x+c t • endUnitAxis i∈S := by
    apply interior_subset (rS ?_)
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,basis,mul_one]
    exact (abs_le.mpr (cB t)).trans_lt (by dsimp [d];linarith only [r₀])
  let γ : ℝ→S := fun t=>⟨x+c t • endUnitAxis i,L t⟩
  have γC : Continuous γ :=
    (continuous_const.add (cC.smul continuous_const)).subtype_mk L
  have γE (t : ℝ) (h : t∈Icc (-d) d) : (γ t).val=x+t • endUnitAxis i := by
    change x+c t • endUnitAxis i=x+t • endUnitAxis i
    rw [cE t h]
  have z : (0:ℝ)∈Icc (-d) d := ⟨by linarith only [d₀],d₀.le⟩
  have γ0 : γ 0=⟨x,interior_subset xS⟩ := by
    apply Subtype.ext
    simpa only [zero_smul,add_zero] using (γE 0 z)
  let k := fun t : ℝ=>v.val.1 (γ t)
  have kC : Continuous k := v.val.1.continuous.comp γC
  have I := intervalIntegral.integral_hasDerivAt_right (kC.intervalIntegrable 0 0)
    (kC.stronglyMeasurableAtFilter volume (𝓝 0)) kC.continuousAt
  have H : (fun t=>actualFillingHolderWriteValue α u (x+t • endUnitAxis i))=ᶠ[𝓝 (0:ℝ)]
      (fun t=>u.val.1 (γ 0)+∫ s in 0..t,k s) := by
    filter_upwards [ball_mem_nhds (0:ℝ) d₀] with t ht
    have ht₀ : |t|<d := by simpa only [mem_ball,Real.dist_eq,sub_zero] using ht
    have ht' : t∈Icc (-d) d := abs_le.mp ht₀.le
    let T : ActualFillingHolderAxisSegment S :=
      { center:=x, axis:=i, left:=0, right:=t, path:=γ, pathContinuous:=γC
        reads:=fun s hs=>γE s (show s∈Icc (-d) d from
          ⟨(le_min z.1 ht'.1).trans hs.1,hs.2.trans (max_le z.2 ht'.2)⟩) }
    have P := FTC T rfl
    change u.val.1 (γ t)-u.val.1 (γ 0)=(∫ s in 0..t,k s) at P
    have mem : x+t • endUnitAxis i∈S := γE t ht' ▸ (γ t).property
    change actualFillingHolderWriteValue α u (x+t • endUnitAxis i)=_
    have V : actualFillingHolderWriteValue α u (x+t • endUnitAxis i)=u.val.1 (γ t) := by
      unfold actualFillingHolderWriteValue
      rw [dite_eq_left mem]
      exact congrArg (fun p : S=>u.val.1 p) (Subtype.ext (γE t ht').symm)
    rw [V]
    linarith only [P]
  have D := (I.const_add (u.val.1 (γ 0))).congr_of_eventuallyEq H
  change HasDerivAt _ (v.val.1 (γ 0)) 0 at D
  rwa [γ0] at D

theorem actualFilling_closed_holder_chart_first_axis_actual
    {S : Set SpaceModel} (α : ℝ) (j : ActualFillingClosedHolderJet S α)
    (x : SpaceModel) (xS : x∈interior S) (i : Ix3) :
    HasDerivAt (fun t : ℝ=>actualFillingHolderWriteValue α j.val.1 (x+t • endUnitAxis i))
      ((actualFillingLocalHolderFirst S α i j.val).val.1 ⟨x,interior_subset xS⟩) 0 :=
  actualFilling_holder_FTC_reads_one_true_axis_derivative α _ _ x xS i (fun T eq=>by
    simpa only [eq] using actualFilling_closed_holder_first_reads_exact_FTC α j T)

theorem actualFilling_closed_holder_chart_second_axis_actual
    {S : Set SpaceModel} (α : ℝ) (j : ActualFillingClosedHolderJet S α)
    (x : SpaceModel) (xS : x∈interior S) (i k : Ix3) :
    HasDerivAt (fun t : ℝ=>actualFillingHolderWriteValue α (actualFillingLocalHolderFirst S α i j.val) (x+t • endUnitAxis k))
      ((actualFillingLocalHolderSecond S α i k j.val).val.1 ⟨x,interior_subset xS⟩) 0 :=
  actualFilling_holder_FTC_reads_one_true_axis_derivative α _ _ x xS k (fun T eq=>by
    simpa only [eq] using actualFilling_closed_holder_second_reads_exact_FTC α j i T)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_holder_FTC_reads_one_true_axis_derivative
#print axioms EMClassification.Tod4.actualFilling_closed_holder_chart_first_axis_actual
#print axioms EMClassification.Tod4.actualFilling_closed_holder_chart_second_axis_actual
