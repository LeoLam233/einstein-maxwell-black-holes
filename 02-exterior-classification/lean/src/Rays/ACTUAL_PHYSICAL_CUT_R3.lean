import RAY_ACTUAL_SHORTER_SHOT
import RAY_ACTUAL_SPHERE_COVERAGE
import NULL_AREA_RATIONAL_CUT_R5

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {time s : ℝ} {a : ActualEndUnitSphere}

def admittedRay (x₀ : H.outside) (hR : H.R < R) (time : ℝ) (a : ActualEndUnitSphere) (s : ℝ) : Prop :=
  ∃ E : H.ActualSphereRay x₀ hR, E.time = time ∧ E.final = a ∧
    ∃ k f, E.Shot E.start s k f

theorem admittedRay_pos (h : H.admittedRay x₀ hR time a s) : 0 < s := by
  obtain ⟨E,_,_,k,f,h⟩ := h
  exact h.pos

theorem admittedRay_down (hs : H.GoodSphere R) (h : H.admittedRay x₀ hR time a s)
    {r : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    H.admittedRay x₀ hR time a r := by
  obtain ⟨E,hTime,hLabel,k,f,h⟩ := h
  obtain ⟨Q,hQL,hQT,l,g,hQ⟩ := h.shorter_shot hs Relation.ReflTransGen.refl hr hrs
  exact ⟨Q,hQT.trans hTime,hQL.trans hLabel,l,g,hQ⟩

/-- The actual cutoff uses rational tests of admitted physical rays. -/
def physicalRayCut (x₀ : H.outside) (hR : H.R < R) (time : ℝ) (a : ActualEndUnitSphere) : ENNReal :=
  rationalRayCut (fun q => {b | H.admittedRay x₀ hR time b q}) a

theorem physicalRayCut_open (hs : H.GoodSphere R) (hs₀ : 0 < s) :
    ENNReal.ofReal s < H.physicalRayCut x₀ hR time a ↔
      ∃ t > s, H.admittedRay x₀ hR time a t := by
  classical
  unfold physicalRayCut rationalRayCut
  constructor
  · intro h
    obtain ⟨q,hq⟩ := lt_iSup_iff.mp h
    by_cases hmem : H.admittedRay x₀ hR time a q
    · simp only [mem_ofPred_eq,ite_eq_left hmem] at hq
      exact ⟨q, (ENNReal.ofReal_lt_ofReal_iff'.mp hq).1, hmem⟩
    · simp only [mem_ofPred_eq,ite_eq_right hmem,not_lt_zero] at hq
  · rintro ⟨t,hst,ht⟩
    obtain ⟨q,hsq,hqt⟩ := exists_rat_btwn hst
    have hq := admittedRay_down hs ht (hs₀.trans hsq) hqt.le
    apply lt_of_lt_of_le _ (le_iSup _ q)
    simp only [mem_ofPred_eq,ite_eq_left hq]
    exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hsq,hs₀.trans hsq⟩

theorem physicalRayCut_open_admitted (hs : H.GoodSphere R) (hs₀ : 0 < s)
    (hs' : ENNReal.ofReal s < H.physicalRayCut x₀ hR time a) :
    H.admittedRay x₀ hR time a s := by
  obtain ⟨t,ht,h⟩ := (physicalRayCut_open hs hs₀).mp hs'
  exact admittedRay_down hs h hs₀ ht.le

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.admittedRay_pos
#print axioms EMClassification.ClassificationInput.admittedRay_down
#print axioms EMClassification.ClassificationInput.physicalRayCut_open
#print axioms EMClassification.ClassificationInput.physicalRayCut_open_admitted
