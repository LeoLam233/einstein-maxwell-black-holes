import C30RLead14FiniteBandPathBookR4
import DOC_ACTUAL_FLOWBOX_ORBIT_PROJECTION_R2

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace ContinuousLinearMap
open scoped Topology ContDiff Manifold
noncomputable section

variable {B C : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [TopologicalSpace C] [ChartedSpace (ℝ×ℝ) C]

local notation "I" => 𝓘(ℝ,ℝ×ℝ)
local notation "J" => (RModel.prod I)

/-- The circle-flow tangent at every angular phase is the same
original angular generator at the reached label. In particular no
term proportional to the total global stationary time occurs in
the radial derivative of the collar. -/
theorem c30rTod5_true_angular_flow_phase_velocity_reads_its_original_generator
    (P : StationaryFlow C)
    (PS : ContMDiff J I ∞ (fun z : ℝ×C=>P.eval z.1 z.2))
    (p : C) (t : ℝ) :
    mfderiv RModel I (fun a : ℝ=>P.eval a p) t (1:ℝ)=
      mfderiv RModel I (fun a : ℝ=>P.eval a (P.eval t p)) 0 (1:ℝ) := by
  let f := fun a : ℝ=>P.eval a (P.eval t p)
  let d := fun a : ℝ=>a-t
  have fs : ContMDiff RModel I ∞ f := PS.comp (contMDiff_id.prodMk contMDiff_const)
  have dD : HasFDerivAt d (ContinuousLinearMap.id ℝ ℝ) t :=
    (hasFDerivAt_id t).sub_const t
  have eq : (fun a : ℝ=>P.eval a p)=f∘d := by
    funext a
    change P.eval a p=P.eval (a-t) (P.eval t p)
    rw [←P.add,sub_add_cancel]
  rw [eq,mfderiv_comp _ (fs.contMDiffAt.mdifferentiableAt (by simp)) dD.hasMFDerivAt.mdifferentiableAt,
    dD.hasMFDerivAt.mfderiv]
  change mfderiv RModel I f (t-t) (1:ℝ)=_
  rw [sub_self]

/-- A true opened finite collar, with the original angular flow
and its own co-rotating characteristic direction, produces the
entire signed two-way path-book input. The only estimates needed
are scalar readings on the compact space of radius and material
label. The group law extends them to every angular clock phase. -/
theorem c30rTod5_the_true_angular_collars_scalar_physical_readings_pay_one_filled_material_path_band
    [Nonempty C] [CompactSpace C]
    (A : B→ℝ) (h : ActualFillingWrittenSpatialBlock B) (Z : (p : B)→ActualFillingWrittenVector p)
    (P : StationaryFlow C)
    (PS : ContMDiff J I ∞ (fun z : ℝ×C=>P.eval z.1 z.2))
    (D : ℝ×C→B) (U : Opens (ℝ×C))
    (all : ∀ (r : ℝ) (y : C),r∈Icc (0:ℝ) 1→(r,y)∈U)
    (DS : ContMDiffOn J CutModel ∞ D U)
    (m : ℝ→ℝ) (mC : Continuous m) :
    let Y (y : C) : ℝ×ℝ := mfderiv RModel I (fun t : ℝ=>P.eval t y) 0 (1:ℝ)
    let W := Icc (0:ℝ) 1×ˢ(univ : Set C)
    let K (q : ℝ×C) : (ℝ×(ℝ×ℝ))→L[ℝ]SpaceModel := mfderiv J CutModel D q
    let G (q : ℝ×C) := K q (0,Y q.2)
    let R (q : ℝ×C) := K q (1,0)
    let V (q : ℝ×C) := (-m q.1) • G q
    let p₀ (q : ℝ×C) := filledADMShiftPair (A (D q)) (h (D q)) (Z (D q)) 1 (1,V q) (1,V q)
    let p₁ (q : ℝ×C) := h (D q) (V q+Z (D q)) (R q)+h (D q) (R q) (V q+Z (D q))
    let p₂ (q : ℝ×C) := h (D q) (R q) (R q)
    ContinuousOn p₀ W→ContinuousOn p₁ W→ContinuousOn p₂ W→
    (∀ q∈W,p₀ q<0)→
    ∃ F : C30RLead14FilledPhysicalBand A h Z C,
      F.point=(fun y z=>D (z.2,P.eval z.1 y)) ∧ F.speed=m := by
  intro Y W K G R V p₀ p₁ p₂ c₀ c₁ c₂ cone
  have Wc : IsCompact W := isCompact_Icc.prod isCompact_univ
  have WN : W.Nonempty := ⟨(0,Classical.choice inferInstance),⟨⟨le_rfl,zero_le_one⟩,mem_univ _⟩⟩
  obtain ⟨q₀,h₀,G₀⟩ := Wc.exists_isMaxOn WN c₀
  obtain ⟨q₁,_h₁,G₁⟩ := Wc.exists_isMaxOn WN c₁.abs
  obtain ⟨q₂,_h₂,G₂⟩ := Wc.exists_isMaxOn WN c₂.abs
  let δ := -(p₀ q₀)
  let M := |p₁ q₁|+|p₂ q₂|
  have δ₀ : 0<δ := neg_pos.mpr (cone q₀ h₀)
  have M₀ : 0≤M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let b (p : C) (z : ℝ×ℝ) : ℝ×C := (z.2,P.eval z.1 p)
  have S (p : C) : ContMDiff I J ∞ (b p) := by
    have pf : ContMDiff I RModel ∞ (fun z : ℝ×ℝ=>z.1) := contMDiff_iff_contDiff.mpr contDiff_fst
    have ps : ContMDiff I RModel ∞ (fun z : ℝ×ℝ=>z.2) := contMDiff_iff_contDiff.mpr contDiff_snd
    exact ps.prodMk (PS.comp (pf.prodMk contMDiff_const))
  let O (p : C) : Opens (ℝ×ℝ) := ⟨(b p) ⁻¹' (U:Set (ℝ×C)),U.isOpen.preimage (S p).continuous⟩
  have xd (p : C) (θ r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
      let Db : (ℝ×ℝ)→L[ℝ]SpaceModel := mfderiv I CutModel (D∘b p) (θ,r)
      Db (1,0)=G (r,P.eval θ p) ∧ Db (0,1)=R (r,P.eval θ p) := by
    let q := (r,P.eval θ p)
    let v := fun a : ℝ=>P.eval a p
    have vs : ContMDiff RModel I ∞ v := PS.comp (contMDiff_id.prodMk contMDiff_const)
    have vD : MDifferentiableAt RModel I v θ := vs.contMDiffAt.mdifferentiableAt (by simp)
    have fstD : HasMFDerivAt I RModel (fun z : ℝ×ℝ=>z.1) (θ,r) (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
      (hasFDerivAt_fst (p:=(θ,r))).hasMFDerivAt
    have sndD : HasMFDerivAt I RModel (fun z : ℝ×ℝ=>z.2) (θ,r) (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      (hasFDerivAt_snd (p:=(θ,r))).hasMFDerivAt
    have line := vD.hasMFDerivAt.comp (θ,r) fstD
    have D_b : HasMFDerivAt I J (b p) (θ,r)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((mfderiv RModel I v θ).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ))) :=
      sndD.prodMk line
    have D_D : MDifferentiableAt J CutModel D q :=
      (DS.contMDiffAt (U.isOpen.mem_nhds (all r (P.eval θ p) hr))).mdifferentiableAt (by simp)
    have hD : HasMFDerivAt J CutModel D (b p (θ,r)) (K q) := D_D.hasMFDerivAt
    have hcomp := (hD.comp (θ,r) D_b).mfderiv
    dsimp only
    erw [hcomp]
    change (K q (0,mfderiv RModel I v θ (1:ℝ))=G q) ∧ (K q (1,mfderiv RModel I v θ 0)=R q)
    rw [c30rTod5_true_angular_flow_phase_velocity_reads_its_original_generator P PS p θ,map_zero]
    exact ⟨rfl,rfl⟩
  let F : C30RLead14FilledPhysicalBand A h Z C :=
    { point := fun p=>D∘b p
      room := O
      domain := fun p θ r hr=>all r (P.eval θ p) hr
      smooth := fun p=>(DS.of_le (by simp)).comp ((S p).contMDiffOn.of_le (by simp)) (fun _ X=>X)
      speed := m
      speedC := mC
      δ := δ
      M := M
      δ0 := δ₀
      M0 := M₀
      truePrices := by
        intro p θ r hr
        obtain ⟨ha,hb⟩ := xd p θ r hr
        dsimp only
        erw [ha,hb]
        let q : ℝ×C := (r,P.eval θ p)
        have inW : q∈W := ⟨hr,mem_univ _⟩
        change p₀ q≤ -δ ∧ |p₁ q|≤M ∧ p₂ q≤M
        refine ⟨?_,?_,?_⟩
        · rw [show -δ=p₀ q₀ from neg_neg _]
          exact G₀ inW
        · exact (G₁ inW).trans (le_add_of_nonneg_right (abs_nonneg _))
        · exact (le_abs_self _).trans ((G₂ inW).trans (le_add_of_nonneg_left (abs_nonneg _))) }
  exact ⟨F,rfl,rfl⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_true_angular_collars_scalar_physical_readings_pay_one_filled_material_path_band
