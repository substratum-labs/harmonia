const copyButton = document.querySelector("#copy");
const commands = document.querySelector("#commands");
const status = document.querySelector("#copy-status");

copyButton.addEventListener("click", async () => {
  try {
    await navigator.clipboard.writeText(commands.textContent);
    status.textContent = "Commands copied.";
    copyButton.textContent = "Copied";
  } catch {
    const selection = window.getSelection();
    selection.selectAllChildren(commands);
    status.textContent = "Commands selected. Use your keyboard shortcut to copy.";
    copyButton.textContent = "Copy commands";
  }
});
