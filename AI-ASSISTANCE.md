# AI assistance in Coloring Rectangles

**Author and responsible maintainer**<br>
Aniket Basu Roy<br>
BITS Pilani, K K Birla Goa Campus

OpenAI ChatGPT and Codex were used extensively in the research and in the preparation of this Lean project. Their contributions included mathematical arguments and proof code as well as editorial work.

## Division of work

Aniket Basu Roy selected the research questions and targets, requested revisions to the mathematical statements and proofs, and directed the scope of the formalization. He ran local build and sandboxed Comparator checks and supplied terminal output for diagnosis.

The AI assistance included the following work.

- Searching the literature, comparing earlier bounds, developing candidate arguments, examining possible gaps, and drafting and revising the manuscript.
- Generating and revising Lean definitions, statements and proofs. Examples include geometric promotion and charging, the duration bound for fractional schedules, and the parameterized potential decrease used in rounding.
- Preparing finite arithmetic checks in Python, diagnosing compiler errors and warnings, porting the development to Lean 4.37.1, and preparing the Comparator statements, proofs and verification scripts.
- Comparing the project with the manuscript and preparing the metadata, documentation and release instructions.

The work used repeated instructions, tool executions and revisions following test results. The project did not maintain a complete record of the model versions, prompts, elapsed time, hardware or expenditure for each run. No allocation of authorship by lines of code or percentage is inferred.

## Extent of verification

The two statements selected in [comparator.json](comparator.json) concern the existence bounds in Theorems 1 and 2. The author's local run reported that Lean, con-ron and NanoDa accepted the solution. The distinct statement file [Challenge.lean](Challenge.lean) contains one intentional placeholder per target. The proofs in [Solution.lean](Solution.lean) do not import those placeholders.

The [README](README.md) distinguishes the additional Lean results and the assumptions of the algorithmic reductions. Mechanical proof checking does not establish the correspondence between Lean and every informal claim, the correctness of the bibliography, novelty, or the running times claimed in the paper. A check performed with AI assistance is not represented as independent peer review.

The author is responsible for the claims, source attributions and submitted version. The project records the assistance in [formalization.yaml](formalization.yaml) under `automation`.
