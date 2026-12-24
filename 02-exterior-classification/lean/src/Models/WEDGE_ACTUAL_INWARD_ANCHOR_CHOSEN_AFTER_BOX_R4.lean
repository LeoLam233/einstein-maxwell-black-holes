import TOD2_WEDGE_ACTUAL_FIRST_JET_ON_ANCHORED_SEGMENT_R4
import Mathlib.Topology.Order.Basic

/-! Pick the actual within-side anchor after the fixed
ODE box and its open parameter neighborhood are known.
Every sufficiently near endpoint then uses that one anchor
and its real jet, while keeping the inward chord inequality. -/
namespace EMClassification
open Set Filter Function
open scoped Topology
noncomputable section
set_option maxRecDepth 4520
set_option maxHeartbeats 3750000

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "X" => (E×ℝ)
local notation "J" => (ℝ×(X→L[ℝ]ℝ))

theorem norm_actual_wedge_anchor_after_fixed_open_box
    (a:E→ℝ) (S:Set E) (o:X) (top C:ℝ)
    (cut:o.2=a o.1) (base:o.1∈S) (htop:o.2<top)
    (f:X→ℝ) (j:J)
    (lim:Tendsto (fun t:ℝ=>normOriginalWedgeFirstJet f (o.1,o.2+t)) (𝓝[>] (0:ℝ)) (𝓝 j))
    (B:Set (X×X×J)) (Bo:IsOpen B) (pB:(o,o,j)∈B) :
    ∃p:X, p∈originalWedgeEpigraph a S top ∧ p.1=o.1 ∧
      ∃U:Set X,IsOpen U ∧ o∈U ∧ ∀q∈U,
        (p,q,normOriginalWedgeFirstJet f p)∈B ∧ C*‖p.1-q.1‖<p.2-q.2 := by
  let line := fun t:ℝ=>(o.1,o.2+t)
  have lineC : Continuous line := continuous_const.prodMk (continuous_const.add continuous_id)
  have lineT : Tendsto line (𝓝[>] (0:ℝ)) (𝓝 o) := by
    have h := lineC.continuousAt (x:=(0:ℝ))
    change Tendsto line (𝓝 (0:ℝ)) (𝓝 (line 0)) at h
    have e : line 0=o := Prod.ext rfl (add_zero _)
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  have E : Tendsto (fun t:ℝ=>(line t,o,normOriginalWedgeFirstJet f (line t)))
      (𝓝[>] (0:ℝ)) (𝓝 (o,o,j)) := by
    have oT : Tendsto (fun _ : ℝ=>o) (𝓝[>] (0:ℝ)) (𝓝 o) := tendsto_const_nhds
    have eq : 𝓝 (o,o,j)=𝓝 o ×ˢ (𝓝 o ×ˢ 𝓝 j) :=
      (nhds_prod_eq : 𝓝 (o,(o,j))=𝓝 o ×ˢ 𝓝 (o,j)).trans
        (congrArg (fun m=>𝓝 o ×ˢ m) (nhds_prod_eq : 𝓝 (o,j)=𝓝 o ×ˢ 𝓝 j))
    rw [eq]
    exact lineT.prodMk (oT.prodMk lim)
  have EB : ∀ᶠ t in 𝓝[>] (0:ℝ), (line t,o,normOriginalWedgeFirstJet f (line t))∈B := E (Bo.mem_nhds pB)
  have height : ∀ᶠ t in (𝓝[>] (0:ℝ)),t<top-o.2 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr htop))
  have pos : ∀ᶠ t in (𝓝[>] (0:ℝ)),0<t := self_mem_nhdsWithin
  obtain ⟨t,tB,tTop,tPos⟩ := (EB.and (height.and pos)).exists
  let p := line t
  have P : p∈originalWedgeEpigraph a S top := by
    refine ⟨base,?_,?_⟩
    · change a o.1<o.2+t
      rw [←cut]
      linarith only [tPos]
    · change o.2+t<top
      linarith only [tTop]
  let K := fun q:X=>(p,q,normOriginalWedgeFirstJet f p)
  let U := K ⁻¹' B ∩ {q:X|C*‖p.1-q.1‖<p.2-q.2}
  have Kc : Continuous K := continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have Lc : Continuous (fun q:X=>C*‖p.1-q.1‖) := continuous_const.mul (continuous_const.sub continuous_fst).norm
  have Rc : Continuous (fun q:X=>p.2-q.2) := continuous_const.sub continuous_snd
  have I : o∈U := by
    refine ⟨tB,?_⟩
    change C*‖o.1-o.1‖<o.2+t-o.2
    simpa only [sub_self,norm_zero,mul_zero,add_sub_cancel_left] using tPos
  exact ⟨p,P,rfl,U,(Bo.preimage Kc).inter (isOpen_lt Lc Rc),I,fun q h=>h⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_wedge_anchor_after_fixed_open_box
