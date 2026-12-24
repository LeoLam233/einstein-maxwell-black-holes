import TOD2_WEDGE_ACTUAL_FIRST_JET_ON_ANCHORED_SEGMENT_R4
import GEODESIC_ACTUAL_PHASE_LOCAL_SOLVE_FIXED_BOX

/-! Rescale a short inward-anchored segment as an autonomous
equilibrium problem. The direction is frozen as an unknown
with zero derivative; at coincident anchor/endpoint the full
system is genuinely stationary, even if the limiting jet is not
zero. This permits the existing fixed-box smooth Volterra inverse. -/
namespace EMClassification
open Set Filter Function GeodesicPath
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4750
set_option maxHeartbeats 4450000

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "X" => (E×ℝ)
local notation "J" => (ℝ×(X→L[ℝ]ℝ))
local notation "V" => (X×X×J)

def normWedgeAnchoredAutonomousHessian
    (F:X×J→X→L[ℝ]X→L[ℝ]ℝ) (y:V) : V :=
  (0,y.1,(y.2.2.2 y.1,F (y.2.1,y.2.2) y.1))

theorem norm_actual_wedge_anchored_autonomous_C2
    (F:X×J→X→L[ℝ]X→L[ℝ]ℝ) (hF:ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (normWedgeAnchoredAutonomousHessian F) := by
  have d : ContDiff ℝ 2 (fun y:V=>y.1) := contDiff_fst
  have q : ContDiff ℝ 2 (fun y:V=>y.2.1) := contDiff_fst.comp contDiff_snd
  have j : ContDiff ℝ 2 (fun y:V=>y.2.2) := contDiff_snd.comp contDiff_snd
  have row : ContDiff ℝ 2 (fun y:V=>y.2.2.2) := contDiff_snd.comp j
  have f : ContDiff ℝ 2 (fun y:V=>F (y.2.1,y.2.2)) := hF.comp (q.prodMk j)
  exact contDiff_const.prodMk (d.prodMk ((row.clm_apply d).prodMk (f.clm_apply d)))

def normWedgeAnchoredPhaseStart (T:ℝ) (y:V) : V :=
  (T⁻¹ • (y.2.1-y.1),y.1,y.2.2)

theorem norm_actual_wedge_anchored_phase_seed_C2 (T:ℝ) :
    ContDiff ℝ 2 (normWedgeAnchoredPhaseStart (E:=E) T) := by
  have x : ContDiff ℝ 2 (fun p:V=>p.1) := contDiff_fst
  have y : ContDiff ℝ 2 (fun p:V=>p.2.1) := contDiff_fst.comp contDiff_snd
  have j : ContDiff ℝ 2 (fun p:V=>p.2.2) := contDiff_snd.comp contDiff_snd
  exact ((y.sub x).const_smul T⁻¹).prodMk (x.prodMk j)

theorem norm_actual_wedge_volterra_parameter_endpoint
    [ProperSpace V] [CompleteSpace V]
    (F:X×J→X→L[ℝ]X→L[ℝ]ℝ) (hF:ContDiff ℝ 2 F) (p:X) (j₀:J) :
    ∃(T:ℝ) (hT:0<T) (U:Set V),IsOpen U ∧ (p,p,j₀)∈U ∧
      ∃sol:V→C(TimeBox T,V),
      ContDiffAt ℝ 2 sol (p,p,j₀) ∧
        ∀y∈U,sol y=ContinuousMap.const _ (normWedgeAnchoredPhaseStart T y)+
          pathPrimitiveCLM T hT.le
            (pathPostcompose (normWedgeAnchoredAutonomousHessian F)
              (norm_actual_wedge_anchored_autonomous_C2 F hF).continuous (sol y)) := by
  let p₀ : V := (0,p,j₀)
  have eq : normWedgeAnchoredAutonomousHessian F p₀=p₀-p₀ := by
    simp [p₀,normWedgeAnchoredAutonomousHessian]
  have z : normWedgeAnchoredAutonomousHessian F p₀=0 := eq.trans (sub_self p₀)
  obtain ⟨T,hT,O,oO,pO,W,Wp,CW,body⟩ := actualGeodesicPhase_localSolve_fixedBox
    (normWedgeAnchoredAutonomousHessian F) (norm_actual_wedge_anchored_autonomous_C2 F hF) p₀ z
  let P := normWedgeAnchoredPhaseStart (E:=E) T
  let U := P ⁻¹' O
  have seed : P (p,p,j₀)=p₀ := by simp [P,normWedgeAnchoredPhaseStart,p₀]
  have R := norm_actual_wedge_anchored_phase_seed_C2 (E:=E) T
  have Q : ContDiffAt ℝ 2 W (P (p,p,j₀)) := seed.symm ▸ CW
  have pU : (p,p,j₀)∈U := by
    change P (p,p,j₀)∈O
    rwa [seed]
  refine ⟨T,hT,U,oO.preimage R.continuous,pU,W ∘ P,
    Q.comp _ R.contDiffAt,?_⟩
  intro y hy
  exact body (P y) hy

end
end EMClassification
#print axioms EMClassification.norm_actual_wedge_anchored_autonomous_C2
#print axioms EMClassification.norm_actual_wedge_anchored_phase_seed_C2
#print axioms EMClassification.norm_actual_wedge_volterra_parameter_endpoint
