import RAY_ACTUAL_LINEAR_SPRAY

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
namespace ActualChartIVP
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel} (A : ActualChartIVP G O z)

def walk (u : GeodesicState) := A.unitArc u 1
def back (v : GeodesicState) := geodesicStateScale (-1) (A.walk (geodesicStateScale (-1) v))

def reversible (v : GeodesicState) :=
  geodesicStateScale (-1) v ∈ A.domain ∧ A.back v ∈ A.domain

theorem walk_smooth {u : GeodesicState} (h : u ∈ A.domain) : ContDiffAt ℝ (1+1) A.walk u := by
  let T := geodesicStateScale A.T⁻¹
  have he : A.walk = geodesicStateScale A.T ∘ (fun w => A.arc w A.finalTime.val) ∘ T := by
    funext a
    simp only [walk,unitArc,mul_one,comp_apply,T,finalTime]
  rw [he]
  exact (geodesicStateScale A.T).contDiff.contDiffAt.comp _
    ((A.arc_contDiffAt (x:=T u) h A.finalTime).comp u T.contDiff.contDiffAt)

theorem back_smooth {v : GeodesicState} (h : geodesicStateScale (-1) v ∈ A.domain) :
    ContDiffAt ℝ (1+1) A.back v :=
  (geodesicStateScale (-1)).contDiff.contDiffAt.comp v
    ((A.walk_smooth h).comp v (geodesicStateScale (-1)).contDiff.contDiffAt)

theorem back_walk (hg : RegularSpray G O) {u : GeodesicState} (h : u ∈ A.domain)
    (hr : geodesicStateScale (-1) (A.walk u) ∈ A.domain) :
    A.back (A.walk u) = u := by
  let L := geodesicStateScale (-1)
  have hI : Icc (0:ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hc : TrueGeodesicArc G O (A.unitArc u) (Icc 0 1) :=
    fun _ ht => A.unitArc_true h _ (hI ht)
  have hd : TrueGeodesicArc G O (A.unitArc (L (A.walk u))) (Icc 0 1) :=
    fun _ ht => A.unitArc_true hr _ (hI ht)
  have h0 : A.unitArc (L (A.walk u)) 0 = L (A.unitArc u (1-0)) := by
    rw [A.unitArc_zero,sub_zero];rfl
  have hj := trueGeodesicArc_unique hg hd hc.reverse h0 (right_mem_Icc.mpr zero_le_one)
  change L (A.unitArc (L (A.walk u)) 1) = u
  rw [hj]
  simp [L,geodesicStateScale_apply,A.unitArc_zero]

theorem walk_back (hg : RegularSpray G O) {v : GeodesicState} (h : A.reversible v) :
    A.walk (A.back v) = v := by
  have he := A.back_walk hg h.1 h.2
  have hd := congrArg (geodesicStateScale (-1)) he
  have hI (x : GeodesicState) : geodesicStateScale (-1) (geodesicStateScale (-1) x) = x := by
    simp [geodesicStateScale_apply]
  unfold back at hd ⊢
  rw [hI,hI] at hd
  exact hd

theorem walk_back_near (hg : RegularSpray G O) {v : GeodesicState} (h : A.reversible v) :
    A.walk ∘ A.back =ᶠ[𝓝 v] id := by
  have hm := (geodesicStateScale (-1)).continuous.continuousAt.eventually
    (A.domain_open.eventually_mem h.1)
  have hn := (A.back_smooth h.1).continuousAt.eventually (A.domain_open.eventually_mem h.2)
  filter_upwards [hm,hn] with w hw hw'
  exact A.walk_back hg ⟨hw,hw'⟩

theorem linear_back (hg : RegularSpray G O) {v : GeodesicState} (h : A.reversible v)
    (w : GeodesicState) :
    ∃ W, LinearArc G (A.unitArc (A.back v)) W ∧ W 0 = fderiv ℝ A.back v w ∧ W 1 = w := by
  let c := fun t : ℝ => v + t • w
  have h0 : c 0 = v := by simp [c]
  have hc : HasDerivAt c w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have hd := ((A.back_smooth h.1).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hc h0.symm
  obtain ⟨W,hW,he⟩ := A.unit_variation hg h.2 (fderiv ℝ A.back v w)
  have ht := he (A.back ∘ c) (congrArg A.back h0) hd
  refine ⟨W,hW,?_,?_⟩
  · have he₀ := ht _ (left_mem_Icc.mpr zero_le_one)
    simp only [A.unitArc_zero] at he₀
    exact he₀.unique hd
  have he₁ := ht _ (right_mem_Icc.mpr zero_le_one)
  apply he₁.unique
  apply hc.congr_of_eventuallyEq
  have hu : Tendsto c (𝓝 0) (𝓝 v) := h0 ▸ hc.continuousAt.tendsto
  exact (A.walk_back_near hg h).comp_tendsto hu

end ActualChartIVP
end
end EMClassification
#print axioms EMClassification.ActualChartIVP.walk_smooth
#print axioms EMClassification.ActualChartIVP.back_smooth
#print axioms EMClassification.ActualChartIVP.back_walk
#print axioms EMClassification.ActualChartIVP.walk_back
#print axioms EMClassification.ActualChartIVP.walk_back_near
#print axioms EMClassification.ActualChartIVP.linear_back
