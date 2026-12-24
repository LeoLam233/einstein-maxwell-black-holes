import RAY_ACTUAL_PHYSICAL_CUT_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {time s : ℝ} {a : ActualEndUnitSphere}

theorem physicalRayCut_ge_admitted (hs : H.GoodSphere R)
    (h : H.admittedRay x₀ hR time a s) :
    ENNReal.ofReal s ≤ H.physicalRayCut x₀ hR time a := by
  classical
  by_contra! hlt
  let c := H.physicalRayCut x₀ hR time a
  have hlt' : c < ENNReal.ofReal s := hlt
  have ht : c ≠ ⊤ := ne_top_of_lt hlt'
  have hc : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal ht
  have hr : c.toReal < s := (ENNReal.ofReal_lt_ofReal_iff (admittedRay_pos h)).mp
    (by rwa [hc])
  obtain ⟨q,hcq,hqs⟩ := exists_rat_btwn hr
  have hq : H.admittedRay x₀ hR time a q :=
    admittedRay_down hs h (ENNReal.toReal_nonneg.trans_lt hcq) hqs.le
  have hupper : ENNReal.ofReal (q:ℝ) ≤ c := by
    unfold c physicalRayCut rationalRayCut
    have hU := le_iSup (fun q : ℚ => if H.admittedRay x₀ hR time a q
      then ENNReal.ofReal (q:ℝ) else 0) q
    simpa only [mem_ofPred_eq,ite_eq_left hq] using hU
  have hbelow : c < ENNReal.ofReal (q:ℝ) := by
    rw [← hc]
    exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hcq,ENNReal.toReal_nonneg.trans_lt hcq⟩
  exact (not_lt_of_ge hupper) hbelow

theorem admittedRay_open_or_cut (hs : H.GoodSphere R)
    (h : H.admittedRay x₀ hR time a s) :
    ENNReal.ofReal s < H.physicalRayCut x₀ hR time a ∨
      ((H.physicalRayCut x₀ hR time a) ≠ ⊤ ∧
        s = (H.physicalRayCut x₀ hR time a).toReal) := by
  rcases (physicalRayCut_ge_admitted hs h).lt_or_eq with hh | hh
  · exact Or.inl hh
  · exact Or.inr ⟨hh ▸ ENNReal.ofReal_ne_top,
      (ENNReal.toReal_ofReal (admittedRay_pos h).le).symm.trans (congrArg ENNReal.toReal hh)⟩

end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.physicalRayCut_ge_admitted
#print axioms EMClassification.ClassificationInput.admittedRay_open_or_cut
