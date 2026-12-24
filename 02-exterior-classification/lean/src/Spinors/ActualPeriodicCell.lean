import integration_tod3.SpinActualCubeUniformSobolev
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Actual representative of a point on the one-cell period,
chosen in Ioc to use precisely the already verified product
Lebesgue cube. Off a seam it is a true affine coordinate
translation, and near a seam it reads one of the two collar
faces. These are the geometric facts needed to periodize
the localized Dirac annihilator and elliptic coefficients. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness
open scoped Topology ContDiff
noncomputable section

def periodCellRep (T x : ℝ) : ℝ := T-T*Int.fract (-(x/T))

theorem periodCellRep_mem (T x : ℝ) (hT : 0<T) : periodCellRep T x∈Ioc 0 T := by
  refine ⟨?_,?_⟩
  · exact sub_pos.mpr (mul_lt_of_lt_one_right hT (Int.fract_lt_one _))
  · exact sub_le_self _ (mul_nonneg hT.le (Int.fract_nonneg _))

theorem periodCellRep_read_cell (T x : ℝ) (hT : 0<T) (hx : x∈Ioc 0 T) :
    periodCellRep T x=x := by
  have W : Int.floor (-(x/T))=(-1:ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num only [Int.cast_neg,Int.cast_one,neg_add_cancel]
    exact ⟨by linarith [(div_le_one hT).mpr hx.2],neg_lt_zero.mpr (div_pos hx.1 hT)⟩
  unfold periodCellRep Int.fract
  rw [W]
  push_cast
  field_simp [hT.ne']
  ring

theorem periodCellRep_intShift (T x : ℝ) (hT : 0<T) (k : ℤ) :
    periodCellRep T (x+(k:ℝ)*T)=periodCellRep T x := by
  have E : -((x+(k:ℝ)*T)/T) = -(x/T)+((-k:ℤ):ℝ) := by
    push_cast
    field_simp [hT.ne']
    ring
  unfold periodCellRep
  rw [E,Int.fract_add_intCast]

theorem periodCellRep_periodic (T : ℝ) (hT : 0<T) : Function.Periodic (periodCellRep T) T := by
  intro x
  simpa only [Int.cast_one,one_mul] using periodCellRep_intShift T x hT (1:ℤ)

theorem periodCellRep_away_from_seam (T x : ℝ) (hT : 0<T)
    (h : ∀ n : ℤ,x≠(n:ℝ)*T) :
    ∃ a : ℝ,periodCellRep T =ᶠ[𝓝 x] (fun y=>y+a) := by
  let r := -(x/T)
  let k := Int.floor r
  have L : (k:ℝ)<r := by
    refine lt_of_le_of_ne (Int.floor_le r) (fun eq=>?_ )
    apply h (-k)
    have R := congrArg (fun y : ℝ=>y*T) eq
    change (k:ℝ)*T=(-(x/T))*T at R
    push_cast
    have T₀ := hT.ne'
    field_simp [T₀] at R
    linarith
  have U : r<(k:ℝ)+1 := Int.lt_floor_add_one r
  have N : ∀ᶠ y in 𝓝 r,y∈Ioo (k:ℝ) ((k:ℝ)+1) := isOpen_Ioo.mem_nhds ⟨L,U⟩
  have C : Continuous (fun y : ℝ=>-(y/T)) := (continuous_id.div_const T).neg
  have V : ∀ᶠ y in 𝓝 x,-(y/T)∈Ioo (k:ℝ) ((k:ℝ)+1) := C.continuousAt.eventually N
  refine ⟨T+(k:ℝ)*T,V.mono (fun y Y=>?_ )⟩
  have W : Int.floor (-(y/T))=k := Int.floor_eq_iff.mpr ⟨Y.1.le,Y.2⟩
  change periodCellRep T y=y+(T+(k:ℝ)*T)
  unfold periodCellRep Int.fract
  rw [W]
  field_simp [hT.ne']
  ring

theorem periodCellRep_near_seam (T δ x : ℝ) (hT : 0<T) (hδ : 0<δ) (hδT : δ<T)
    (k : ℤ) (hx : x=(k:ℝ)*T) :
    ∀ᶠ y in 𝓝 x,periodCellRep T y≤δ ∨ T-δ≤periodCellRep T y := by
  have U : ∀ᶠ y in 𝓝 x,y∈Metric.ball x δ := Metric.ball_mem_nhds x hδ
  filter_upwards [U] with y Y
  let t := y-x
  have a : |t|<δ := by simpa only [Metric.mem_ball,Real.dist_eq,t] using Y
  have E : y=t+(k:ℝ)*T := by unfold t; rw [←hx,sub_add_cancel]
  have read : periodCellRep T y=periodCellRep T t := by
    rw [E,periodCellRep_intShift T t hT k]
  have lt₀ : -δ<t := (abs_lt.mp a).1
  have lt₁ : t<δ := (abs_lt.mp a).2
  rw [read]
  by_cases pos : 0<t
  · exact Or.inl ((periodCellRep_read_cell T t hT ⟨pos,(lt₁.trans hδT).le⟩).le.trans lt₁.le)
  · have q : t+T∈Ioc 0 T := ⟨by linarith,by linarith [le_of_not_gt pos]⟩
    have a' : periodCellRep T (t+T)=t+T := periodCellRep_read_cell T (t+T) hT q
    rw [periodCellRep_periodic T hT t] at a'
    exact Or.inr (by rw [a']; linarith)

def cubePeriodRepack (T : ℝ) (x : CubePoint) : CubePoint :=
  ((periodCellRep T x.1.1,periodCellRep T x.1.2),periodCellRep T x.2)

theorem cubePeriodRepack_reads_central (T : ℝ) (hT : 0<T) (x : CubePoint)
    (hx : x∈cubeCell 0 0 0 T) : cubePeriodRepack T x=x := by
  rcases hx with ⟨⟨a,b⟩,c⟩
  change ((periodCellRep T x.1.1,periodCellRep T x.1.2),periodCellRep T x.2)=x
  rw [periodCellRep_read_cell T _ hT (by simpa only [zero_add] using a),
    periodCellRep_read_cell T _ hT (by simpa only [zero_add] using b),
    periodCellRep_read_cell T _ hT (by simpa only [zero_add] using c)]

#print axioms periodCellRep_read_cell
#print axioms periodCellRep_away_from_seam
#print axioms periodCellRep_near_seam
end
end EMClassification.Tod3.SpinWeak
