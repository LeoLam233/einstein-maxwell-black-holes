import integration_tod3.SpinActualPeriodicCell
import integration_tod3.SpinActualWeakSmooth

/-! Genuine smooth periodic continuation through all faces, edges,
and corners of the actual cubical cell. In the interior the same
smooth field is read by affine translations. At a seam the same
field is constant on the specified collars, so no weak boundary
defect is introduced by the continuation. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness
open scoped Topology ContDiff
noncomputable section

def periodCellCoord (i : Fin 3) (x : CubePoint) : ℝ :=
  if i=0 then x.1.1 else if i=1 then x.1.2 else x.2

theorem periodCellCoord_continuous (i : Fin 3) : Continuous (periodCellCoord i) := by
  fin_cases i
  · exact continuous_fst.comp continuous_fst
  · exact continuous_snd.comp continuous_fst
  · exact continuous_snd

theorem periodCellCoord_repack (T : ℝ) (i : Fin 3) (x : CubePoint) :
    periodCellCoord i (cubePeriodRepack T x)=periodCellRep T (periodCellCoord i x) := by
  fin_cases i <;> rfl

def periodClosedCell (T : ℝ) : Set CubePoint :=
  {x | ∀ i : Fin 3,periodCellCoord i x∈Icc 0 T}

def periodInnerCell (T δ : ℝ) : Set CubePoint :=
  {x | ∀ i : Fin 3,periodCellCoord i x∈Ioo δ (T-δ)}

def actualCubePeriodized {B : Type*} (T : ℝ) (u : CubePoint→B) (x : CubePoint) : B :=
  u (cubePeriodRepack T x)

theorem cubePeriodRepack_closed_cell (T : ℝ) (hT : 0<T) (x : CubePoint) :
    cubePeriodRepack T x∈periodClosedCell T := by
  intro i
  rw [periodCellCoord_repack]
  exact Ioc_subset_Icc_self (periodCellRep_mem T _ hT)

theorem actualCubePeriodized_reads {B : Type*} (T : ℝ) (hT : 0<T) (u : CubePoint→B)
    (x : CubePoint) (hx : x∈cubeCell 0 0 0 T) :
    actualCubePeriodized T u x=u x := by
  unfold actualCubePeriodized
  rw [cubePeriodRepack_reads_central T hT x hx]

theorem actualCubePeriodized_axis_periods {B : Type*} (T : ℝ) (hT : 0<T) (u : CubePoint→B)
    (i : Fin 3) (x : CubePoint) :
    actualCubePeriodized T u (x+T • cubeCoordinate i)=actualCubePeriodized T u x := by
  unfold actualCubePeriodized
  apply congrArg u
  rcases x with ⟨⟨a,b⟩,c⟩
  fin_cases i <;> simp [cubePeriodRepack,cubeCoordinate,cubeDirectionX,cubeDirectionY,cubeDirectionZ,
    Prod.mk_add_mk,Prod.smul_mk,smul_eq_mul]
  all_goals exact periodCellRep_periodic T hT _

set_option maxHeartbeats 1200000 in
theorem actualCubePeriodized_smooth
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T δ : ℝ) (hT : 0<T) (hδ : 0<δ) (q : δ<T)
    (u : CubePoint→B) (hu : ContDiff ℝ ∞ u) (c : B)
    (collar : ∀ x∈periodClosedCell T,x∉periodInnerCell T δ→u x=c) :
    ContDiff ℝ ∞ (actualCubePeriodized T u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases wall : ∃ i : Fin 3,∃ k : ℤ,periodCellCoord i x=(k:ℝ)*T
  · obtain ⟨i,k,hk⟩ := wall
    have M := periodCellRep_near_seam T δ (periodCellCoord i x) hT hδ q k hk
    have M' := (periodCellCoord_continuous i).continuousAt (x:=x) |>.eventually M
    have E : actualCubePeriodized T u =ᶠ[𝓝 x] (fun _=>c) := M'.mono (fun y hy=>by
      apply collar _ (cubePeriodRepack_closed_cell T hT y)
      intro R
      have ri := R i
      rw [periodCellCoord_repack] at ri
      exact hy.elim (fun L=>(not_lt_of_ge L) ri.1) (fun U=>(not_lt_of_ge U) ri.2))
    exact contDiffAt_const.congr_of_eventuallyEq E
  · have off (i : Fin 3) (k : ℤ) : periodCellCoord i x≠(k:ℝ)*T := fun h=>wall ⟨i,k,h⟩
    obtain ⟨a,A⟩ := periodCellRep_away_from_seam T x.1.1 hT (off 0)
    obtain ⟨b,B'⟩ := periodCellRep_away_from_seam T x.1.2 hT (off 1)
    obtain ⟨c,C⟩ := periodCellRep_away_from_seam T x.2 hT (off 2)
    have A' := A.comp_tendsto ((continuous_fst.comp continuous_fst).continuousAt (x:=x))
    have B'' := B'.comp_tendsto ((continuous_snd.comp continuous_fst).continuousAt (x:=x))
    have C' := C.comp_tendsto (continuous_snd.continuousAt (x:=x))
    let g := fun y : CubePoint=>((y.1.1+a,y.1.2+b),y.2+c)
    have cg : ContDiff ℝ ∞ g :=
      (((contDiff_fst.comp contDiff_fst).add contDiff_const).prodMk
        ((contDiff_snd.comp contDiff_fst).add contDiff_const)).prodMk (contDiff_snd.add contDiff_const)
    have E : actualCubePeriodized T u =ᶠ[𝓝 x] u ∘ g := by
      filter_upwards [A',B'',C'] with y ya yb yc
      change u ((periodCellRep T y.1.1,periodCellRep T y.1.2),periodCellRep T y.2)=u (g y)
      change periodCellRep T y.1.1=y.1.1+a at ya
      change periodCellRep T y.1.2=y.1.2+b at yb
      change periodCellRep T y.2=y.2+c at yc
      rw [ya,yb,yc]
    exact ((hu.comp cg).contDiffAt).congr_of_eventuallyEq E

#print axioms actualCubePeriodized_reads
#print axioms actualCubePeriodized_smooth
end
end EMClassification.Tod3.SpinWeak
