import TOD2_WEDGE_TRUE_ONE_SIDE_JET_HAS_LOCAL_C2_EXTENSION_R6
import Mathlib.Topology.Order.Lattice

/-! The true first-jet evolution equation holds on the
closed exterior side, including the lip. The derivative is
of the genuine Volterra extension, and the original graph
identity only needs to be given on the original open side. -/
namespace EMClassification
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
variable {S:Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
local notation "X" => (S×ℝ)
local notation "J" => (ℝ×(X→L[ℝ]ℝ))

theorem norm_actual_closed_wedge_first_jet_equation
    (u:X→J) (f:X→ℝ) (F:X×J→X→L[ℝ]X→L[ℝ]ℝ)
    (O A:Set X) (Oo:IsOpen O) (Ao:IsOpen A)
    (uC:ContDiffOn ℝ 2 u O) (FC:Continuous F)
    (agrees:∀x∈A,u x=normOriginalWedgeFirstJet f x)
    (differ:∀x∈A,DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (fderiv ℝ f) x)
    (hess:∀x∈A,fderiv ℝ (fderiv ℝ f) x=F (x,normOriginalWedgeFirstJet f x))
    (x:X) (xA:x∈closure A) (xO:x∈O) :
    fderiv ℝ u x=(u x).2.prod (F (x,u x)) := by
  have fuel (y:X) (hy:y∈A) : fderiv ℝ u y=(u y).2.prod (F (y,u y)) := by
    have E : u=ᶠ[𝓝 y] normOriginalWedgeFirstJet f :=
      (show ∀ᶠ z in 𝓝 y,z∈A from Ao.mem_nhds hy).mono (fun z hz=>agrees z hz)
    have d := ((differ y hy).1.hasFDerivAt).prodMk ((differ y hy).2.hasFDerivAt)
    rw [E.fderiv_eq]
    calc
      _ = fderiv ℝ (fun z:X=>(f z,fderiv ℝ f z)) y := rfl
      _ = (fderiv ℝ f y).prod (fderiv ℝ (fderiv ℝ f) y) := d.fderiv
      _ = _ := by rw [hess y hy,agrees y hy];rfl
  let _ : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp xA
  have c : ContDiffAt ℝ 2 u x := (uC x xO).contDiffAt (Oo.mem_nhds xO)
  have uc := c.continuousAt
  apply ContinuousLinearMap.ext
  intro v
  let r : X→J := fun y=>((u y).2 v,F (y,u y) v)
  have left : ContinuousAt (fun y=>fderiv ℝ u y v) x :=
    ((c.fderiv_right (m:=1) (by decide)).continuousAt).clm_apply continuousAt_const
  have right : ContinuousAt r x :=
    ((uc.snd).clm_apply continuousAt_const).prodMk
      ((FC.continuousAt.comp (continuousAt_id.prodMk uc)).clm_apply continuousAt_const)
  have Aev : ∀ᶠ y in 𝓝[A] x,y∈A := self_mem_nhdsWithin
  have same : (fun y=>fderiv ℝ u y v)=ᶠ[𝓝[A] x] r :=
    Aev.mono (fun y hy=>by
      change fderiv ℝ u y v=r y
      rw [fuel y hy]
      rfl)
  have eq := tendsto_nhds_unique_of_eventuallyEq left.continuousWithinAt right.continuousWithinAt same
  exact eq

end
end EMClassification
#print axioms EMClassification.norm_actual_closed_wedge_first_jet_equation
