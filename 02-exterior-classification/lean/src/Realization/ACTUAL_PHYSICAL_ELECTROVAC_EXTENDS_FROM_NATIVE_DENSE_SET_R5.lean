import TOD2_REALIZATION_ACTUAL_ELECTROVAC_FROM_EVENTUAL_TRUE_POINTS
import TOD2_NORM_HARMONIC_ACTUAL_ORIGINAL_REAL_TAIL_ELECTROVAC_R7

/-! Density in the actual manifold prolongs its own two electrovac
tensors; the physical coefficients and their derivatives are kept in
the same receiving chart. -/
namespace EMClassification.ConverseGlue
open Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem converse_actual_physical_electrovac_extends_from_native_dense
    {X:Type*} [TopologicalSpace X] [ChartedSpace SpaceTimeModel X] [IsManifold STModel ∞ X]
    (g F:MetricField X) (gS:SmoothTwoTensor g) (FS:SmoothTwoTensor F) (L:LorentzSignature g)
    (D:Set X) (DD:Dense D)
    (P:∀(p:X) (y:SpaceTimeModel),y∈(extChartAt STModel p).target→
      (extChartAt STModel p).symm y∈D→EinsteinMaxwellAt (coordTensor g p) (coordTensor F p) y) :
    PhysicalEquations g F := by
  intro p y Y
  let e:=extChartAt STModel p
  let x:=e.symm y
  have X₀ : x∈e.source:=e.map_target Y
  have X₁ : e x=y:=e.right_inv Y
  let l:=𝓝[D] x
  let _ : NeBot l:=mem_closure_iff_nhdsWithin_neBot.mp (DD x)
  have xL : Tendsto (id:X→X) l (𝓝 x) := nhdsWithin_le_nhds
  have C : ContinuousAt (e:X→SpaceTimeModel) x := by
    change ContinuousAt (extChartAt STModel p : X→SpaceTimeModel) x
    exact continuousAt_extChartAt' X₀
  have yL₀ : Tendsto (e:X→SpaceTimeModel) l (𝓝 (e x)) :=
    C.tendsto.mono_left (show l≤𝓝 x from nhdsWithin_le_nhds)
  have yL : Tendsto (e:X→SpaceTimeModel) l (𝓝 y) := X₁ ▸ yL₀
  have E₀ : ∀ᶠ z in l,EinsteinMaxwellAt (coordTensor g p) (coordTensor F p) (e z) := by
    have hs : ∀ᶠ z in l,z∈e.source := xL.eventually ((isOpen_extChartAt_source p).mem_nhds X₀)
    have hd : ∀ᶠ z in l,z∈D := self_mem_nhdsWithin
    filter_upwards [hs,hd] with z T A
    have h : e.symm (e z)=z := e.left_inv T
    have N : e.symm (e z)∈D := Eq.mpr (congrArg (fun w:X=>w∈D) h) A
    have M : e z∈e.target := e.map_source T
    exact P p (e z) M N
  have rows (B:MetricField X) (BS:SmoothTwoTensor B) (i j:Ix4) :
      ContDiffAt ℝ ∞ (fun t=>coordTensor B p t i j) y := by
    have CB := (actualChartB_smooth B BS p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds Y)
    have A := (CB.clm_apply (contDiffAt_const (c:=eAxis i))).clm_apply (contDiffAt_const (c:=eAxis j))
    exact (show (fun t=>chartB (coordTensor B p) t (eAxis i) (eAxis j))=(fun t=>coordTensor B p t i j) from
      funext (fun t=>chartB_axes _ t i j)) ▸ A
  exact converse_actual_electrovac_extends_along_original_eventual_chart_points l
    (coordTensor g p) (coordTensor F p) y (rows g gS)
    (norm_actual_original_coordTensor_metric_det_negative g L p y Y) (rows F FS) e yL E₀

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.converse_actual_physical_electrovac_extends_from_native_dense
