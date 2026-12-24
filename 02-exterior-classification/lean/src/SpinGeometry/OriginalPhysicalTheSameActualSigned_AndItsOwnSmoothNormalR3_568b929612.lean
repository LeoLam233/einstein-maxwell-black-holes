import C30RSeatSpin.OriginalPhysicalTheSameFiniteSignedRoomWritersSupplyTheOneSmoothInwardBandOfTheActualPhysicalDoubleR4

/-! The same genuinely invertible physical crossing coordinates pay both
directions of regularity. Locally the signed normal is the first slot of
the inverse of the fixed physical linear change of coordinates. The
inward writer from the very same products therefore needs neither an
extra smooth normal table nor another smooth angular body. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {X I E F : Type*} {C : I→Type*} [TopologicalSpace X] [∀i,TopologicalSpace (C i)]
  [∀i,Nonempty (C i)] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F X] [∀i,ChartedSpace E (C i)]
local notation "A" => 𝓘(ℝ,E)
local notation "B" => 𝓘(ℝ,F)
local notation "R" => 𝓘(ℝ,ℝ)

theorem the_same_actual_signed_spatial_coordinate_changes_write_both_the_smooth_inward_band_and_its_own_smooth_normal
    (s : X→ℝ) (ρ : X≃ₜ X) (fix : ∀x,s x=0 → ρ x=x)
    (a : ℝ) (ap : 0<a) (U : I→Set X) (uo : ∀i,IsOpen (U i))
    (J : ∀i,U i≃ₜ C i×Ioo (-a) a)
    (covers : ∀x,s x∈Ioo (-a) a → ∃i,x∈U i)
    (read : ∀i x,(J i x).2.val=s x.val)
    (angular : ∀i (p : C i), ContMDiffOn A A ∞ (chartAt E p).symm (chartAt E p).target)
    (sameRoom : ∀i (p : C i) r,r∈Ioo (-a) a →
      ∃ (V : Set (C i×ℝ)) (k : OpenPartialHomeomorph X F) (θ : OpenPartialHomeomorph (C i) E)
        (L : (ℝ×E)≃L[ℝ] F),
        IsOpen V ∧ (p,r)∈V ∧ ContMDiffOn B B ∞ k k.source ∧ ContMDiffOn B B ∞ k.symm k.target ∧
        ContMDiffOn A A ∞ θ θ.source ∧
        ∀ z∈V,∃ hz : z.2∈Ioo (-a) a,z.1∈θ.source ∧
          L (z.2,θ z.1)∈k.target ∧
          ((J i).symm (z.1,⟨z.2,hz⟩)).val=k.symm (L (z.2,θ z.1))) :
    let Ω := Σi,C i
    letI : ChartedSpace E Ω := nativeActualDisjointFiniteAngularChartedSpace (C:=C) (E:=E)
    let W := (univ : Set Ω)×ˢIoo (-a) a
    (∀i,ContMDiffOn B R ∞ s (U i)) ∧
    ∃ ι : Ω×ℝ→X,ContMDiffOn ((𝓘(ℝ,E)).prod R) B ∞ ι W ∧
      (∀ i (y : C i) r (hr : r∈Ioo (-a) a),ι (⟨i,y⟩,r)=((J i).symm (y,⟨r,hr⟩)).val) ∧
      (∀ y r,r∈Ioo (-a) a → s (ι (y,r))=r) ∧
      (∀ x,s x∈Ioo (-a) a → ∃ y,ι (y,s x)=x) ∧
      ∀ y,ρ (ι (y,0))=ι (y,0) := by
  classical
  let Ω := Σi,C i
  letI : ChartedSpace E Ω := nativeActualDisjointFiniteAngularChartedSpace (C:=C) (E:=E)
  let W := (univ : Set Ω)×ˢIoo (-a) a
  refine ⟨?_,?_⟩
  · intro i x hxi
    let u : U i := ⟨x,hxi⟩
    let g (y : U i) : C i×ℝ := ((J i y).1,(J i y).2.val)
    have gc : Continuous g := (continuous_fst.comp (J i).continuous).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp (J i).continuous))
    obtain ⟨V,k,θ,L,vo,hV,kf,_,_,write⟩ := sameRoom i (g u).1 (g u).2 (J i u).2.property
    let N : Set X := (Subtype.val : U i→X) '' (g ⁻¹' V)
    have no : IsOpen N := (uo i).isOpenEmbedding_subtypeVal.isOpenMap _ (vo.preimage gc)
    have xn : x∈N := ⟨u,hV,rfl⟩
    let n : F→L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp L.symm.toContinuousLinearMap
    have nS : ContMDiff B R ∞ n := contMDiff_iff_contDiff.mpr n.contDiff
    have atPoint (w : U i) (hw : g w∈V) : w.val∈k.source ∧
        k w.val=L ((g w).2,θ ((g w).1)) := by
      obtain ⟨ht,_,kt,eq⟩ := write (g w) hw
      have same : (⟨(g w).2,ht⟩ : Ioo (-a) a)=(J i w).2 := Subtype.ext rfl
      change ((J i).symm ((J i w).1,⟨(g w).2,ht⟩)).val=k.symm (L ((g w).2,θ ((g w).1))) at eq
      rw [same,Prod.eta,(J i).symm_apply_apply] at eq
      exact ⟨eq.symm ▸ k.map_target kt,(congrArg k eq).trans (k.right_inv kt)⟩
    have xk : x∈k.source := (atPoint u hV).1
    have equals : s =ᶠ[𝓝 x] (n ∘ k) := by
      filter_upwards [no.mem_nhds xn] with y hy
      obtain ⟨w,hw,rfl⟩ := hy
      rw [Function.comp_apply,(atPoint w hw).2,←read i w]
      change (J i w).2.val=(L.symm (L ((g w).2,θ ((g w).1)))).1
      rw [L.symm_apply_apply]
    exact ((nS.contMDiffAt.comp x ((kf x xk).contMDiffAt
      (k.open_source.mem_nhds xk))).congr_of_eventuallyEq equals).contMDiffWithinAt
  · exact the_actual_signed_finite_chart_writers_make_the_single_literal_inward_band_smooth
      s ρ fix a ap U J covers read angular (fun i p r h=>by
        obtain ⟨V,k,θ,L,vo,pV,_kf,kb,θf,write⟩ := sameRoom i p r h
        exact ⟨V,k,θ,L.toContinuousLinearMap,vo,pV,kb,θf,write⟩)

#print axioms the_same_actual_signed_spatial_coordinate_changes_write_both_the_smooth_inward_band_and_its_own_smooth_normal
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
